module

public import QuantumVDW.DomainSlice
public import QuantumVDW.PackingUniform

/-!
# Removing particles from a separated configuration
## version 0.10 — 20261226. The change of grand energy is bounded by the number removed, uniformly in the range of the attraction.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Corridor
open Packing Slice
variable {d n : ℕ} {g : Gas d} {v : Pt d → ℝ} {R B C α γ μ : ℝ}
  {s u : Finset (Fin n)} {x : Position d n}

def RowBound (v : Pt d → ℝ) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (x : Position d n), separated x → ∀ (i : Fin n) (s : Finset (Fin n)),
    i ∉ s → |∑ j ∈ s, v (x i - x j)| ≤ C

lemma row_bound (hv : FiniteRange v B R) : RowBound v (siteBound d B R) := by
  intro n x hx i s hi
  let t := s.filter (fun j => eucl (x i - x j) < R)
  have he : (∑ j ∈ s, v (x i - x j)) = ∑ j ∈ t, v (x i - x j) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hn => ?_
    exact hv.range _ (le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨hj,h⟩))
  have ht : (t.card : ℝ) ≤ cellCount d (2 * max R 0) := by
    refine card_le_cellCount hx t (fun k => x i k - max R 0) (by positivity) fun j hj k => ?_
    have h := (Finset.mem_filter.mp hj).2
    have ha := (abs_le_eucl (x i - x j) k).trans (h.le.trans (le_max_left R 0))
    rw [Pi.sub_apply, abs_le] at ha
    constructor <;> linarith [ha.1,ha.2]
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _j ∈ t, max B 0 := by
          refine Finset.sum_le_sum fun j hj => (hv.bounded _ (hx i j ?_)).trans (le_max_left _ _)
          rintro rfl
          exact hi (Finset.mem_filter.mp hj).1
    _ ≤ _ := by
          rw [Finset.sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right ht (le_max_right _ _)

theorem uniform_rows (g : Gas d) : ∃ C ≥ 0, ∀ α γ : ℝ, 0 < γ → γ ≤ 1 →
    RowBound (g.potential α γ) (C * (1 + |α|)) := by
  obtain ⟨B,hB⟩ := finiteRange_short g
  obtain ⟨A,hA⟩ := g.long.bounded
  have h0 := (g.long.nonneg 0).trans (hA 0)
  have hn := siteBound_nonneg d B g.r
  have hk : 0 ≤ kacBound d A := by unfold kacBound; positivity
  refine ⟨siteBound d B g.r + kacBound d A,by positivity,?_⟩
  intro α γ hg h1 n x hx i s hi
  have hu := row_bound hB n x hx i s hi
  have hl := (row_bound (finiteRange_kac g.long hA hg) n x hx i s hi).trans
    (siteBound_kac_le h0 hg h1)
  simp only [Gas.potential, mul_assoc, Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [← Finset.mul_sum] at hl
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  nlinarith [mul_le_mul_of_nonneg_left hl (abs_nonneg α),mul_nonneg hn (abs_nonneg α)]

def net (v : Pt d → ℝ) (μ : ℝ) (s : Finset (Fin n)) (x : Position d n) :=
  μ*s.card - interaction v (x ∘ left (frame s))

lemma net_insert (he : ∀ y, v (-y) = v y) (μ : ℝ) {i : Fin n} (hi : i ∉ s) (x : Position d n) :
    net v μ (insert i s) x = net v μ s x + μ - ∑ j ∈ s, v (x i - x j) := by
  have aux : (∑ j ∈ s, if i < j then v (x i - x j) else 0) +
      (∑ j ∈ s, if j < i then v (x j - x i) else 0) = ∑ j ∈ s, v (x i - x j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases lt_or_gt_of_ne (show i ≠ j by rintro rfl; contradiction) with h|h
    · simp [h,h.not_gt]
    · simp only [h,h.not_gt,ite_true,ite_false,zero_add]
      rw [← neg_sub,he]
  simp only [net,interaction_frame,Finset.sum_insert hi,lt_self_iff_false,ite_false,zero_add,
    Finset.sum_add_distrib,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
  linarith

theorem removal (he : ∀ y, v (-y) = v y) (hb : RowBound v C) (μ : ℝ)
    (hx : separated x) (hs : s ⊆ u) :
    net v μ u x ≤ net v μ s x + (|μ| + C) * (u.card - (s.card:ℝ)) := by
  suffices H : ∀ a : Finset (Fin n), Disjoint a s →
      net v μ (a ∪ s) x ≤ net v μ s x + (|μ| + C) * (↑(a ∪ s).card - (s.card:ℝ)) by
    simpa [Finset.sdiff_union_of_subset hs] using H (u \ s) Finset.sdiff_disjoint
  intro a
  induction a using Finset.induction_on with
  | empty => simp
  | insert i a hi ih =>
    intro hd
    obtain ⟨his,hd'⟩ := Finset.disjoint_insert_left.mp hd
    have h : i ∉ a ∪ s := by simp [hi,his]
    rw [Finset.insert_union,net_insert he μ h,Finset.card_insert_of_notMem h]
    push_cast
    linarith [ih hd',le_abs_self μ,(abs_le.mp (hb n x hx i _ h)).1]

end QuantumVDW.Corridor
