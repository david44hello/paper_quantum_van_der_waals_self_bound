module

public import QuantumVDW.CorridorCells
public import QuantumVDW.BonusLoss

/-!
# A gluing inequality for finite waves
## version 0.10 — 20261226. Retain the sharp energy in each piece, the lower block bound on cross attraction, and an error charged to the corridors.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Corridor
open Slice GridCut Kac Packing

variable {d n t : ℕ} {g : Gas d} {D E U : Set (Pt d)} {k m h α γ A C L μ : ℝ}
  {ψ : Sector g n} {Z : Type*} [Fintype Z]

lemma sharp_cap (hp : g.normalized U ψ) (hd : MeasurableSet D)
    (hh : 0 < h) (b : Cell d t) : sharpCount ψ D h b ≤ cellCount d h := by
  have hi σ : Integrable fun x =>
      localCount h b (selected D x) x * ‖ψ.val σ x‖^2 :=
    integrate_selection (f := fun s x => localCount h b s x * ‖ψ.val σ x‖^2) hd
      (fun s => localCount_int ψ h b s σ)
  unfold sharpCount meanPotential
  calc _ ≤ ∑ σ, ∫ x, cellCount d h * ‖ψ.val σ x‖^2 := by
          refine Finset.sum_le_sum fun σ _ =>
            integral_mono_ae (hi σ) ((integrable_norm_sq ψ σ).const_mul _) ?_
          filter_upwards [hp.2.1 σ] with x hx
          by_cases h0 : ψ.val σ x = 0
          · simp [h0]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          classical
          let s := (selected D x).filter fun i => x i ∈ box h (index b)
          have he : localCount h b (selected D x) x = (s.card:ℝ) := by
            simp only [localCount,unitCell,indicator_apply,← Finset.sum_filter,Finset.sum_const,
              nsmul_eq_mul,mul_one,s]
          rw [he]
          refine card_le_cellCount (hx h0).1 s (fun j => h * index b j) hh.le ?_
          intro i hi j
          have hb := (Finset.mem_filter.mp hi).2 j (mem_univ _)
          exact ⟨hb.1,hb.2.le⟩
    _ = cellCount d h := by
        simp only [integral_const_mul,← Finset.mul_sum]
        rw [show (∑ σ, ∫ x, ‖ψ.val σ x‖^2) = 1 from hp.1,mul_one]

lemma sharp_absent (h : ℝ) (b : Cell d t) (hD : Disjoint D (box h (index b))) (ψ : Sector g n) :
    sharpCount ψ D h b = 0 := by
  unfold sharpCount meanPotential
  refine Finset.sum_eq_zero fun σ _ => integral_eq_zero_of_ae (.of_forall fun x => ?_)
  have he : localCount h b (selected D x) x = 0 :=
    Finset.sum_eq_zero fun i hi => indicator_of_notMem
      (fun hc => Set.disjoint_left.mp hD (mem_selected.mp hi) hc) _
  simp [he]

def Assigned (D : Z → Set (Pt d)) (h : ℝ) (t : ℕ) :=
  ∀ b : Cell d t, ∀ i j, i ≠ j → Disjoint (D i) (box h (index b)) ∨ Disjoint (D j) (box h (index b))

lemma capacity {N : Z → ℕ} {ψ : ∀ z, Sector g (N z)} {U D : Z → Set (Pt d)}
    (hp : ∀ z, g.normalized (U z) (ψ z)) (hd : ∀ z, MeasurableSet (D z))
    (hh : 0 < h) (ha : Assigned D h t) (b : Cell d t) :
    ∑ z, sharpCount (ψ z) (D z) h b ≤ cellCount d h := by
  classical
  by_cases h0 : ∀ i, Disjoint (D i) (box h (index b))
  · simp only [fun i => sharp_absent h b (h0 i) (ψ i),Finset.sum_const_zero]
    exact cellCount_nonneg hh.le
  push Not at h0
  obtain ⟨i,hi⟩ := h0
  rw [Finset.sum_eq_single i]
  · exact sharp_cap (hp i) (hd i) hh b
  · exact fun j _ hn => sharp_absent h b ((ha b j i hn).resolve_right hi) _
  · simp

def lossRate (g : Gas d) (α γ h μ C : ℝ) :=
  |μ| + C + rate g α γ h (cellCount d h)

theorem glue [DecidableEq Z] {N : Z → ℕ} {ψ : ∀ z, Sector g (N z)}
    {U D E : Z → Set (Pt d)} {m k : Z → ℝ} {w : Z → Mask d}
    (hp : ∀ z, g.normalized (U z) (ψ z)) (hf : ∀ z, (w z).Fits (D z) (E z) (m z) (k z))
    (hD : ∀ i j, i ≠ j → Canonical.Apart (E i) (E j) g.r)
    (hc : ∀ i, E i ⊆ cube d L) (ha : Assigned D h t)
    (hα : 0 < α) (hg : 0 < γ) (hh : 1 ≤ h) (h1 : γ*h ≤ 1)
    (hC : 0 ≤ C) (hb : RowBound (g.potential α γ) C)
    (hQ : BddAbove (payoffs g (g.potential α γ) μ L)) :
    (∑ z, sharp g (g.potential α γ) μ (ψ z) (D z)) +
      bonus (t := t) g α γ h (fun z => sharpCount (ψ z) (D z) h) / 2 ≤
      g.tot (g.potential α γ) μ L + lossRate g α γ h μ C * (∑ z, m z) + g.K * ∑ z, k z := by
  have hh0 := zero_lt_one.trans_le hh
  obtain ⟨_,hv⟩ := g.finite_potential α hg
  have hw := fun z => Mask.attainable (hf z) (hp z) hv μ h t
  have htrial := domain_bound hα hg hh hD hc hQ hw
  have hcap := capacity hp (fun z => (hf z).outer) hh0 ha
  have hloss := bonus_loss (g := g) hα.le hh0 hg h1 (cellCount_nonneg hh0.le)
    (fun z => Mask.nonneg_amount (w z) (ψ z) h) (fun z => Mask.amount_le (hf z) (hp z) h) hcap
  have hn := Finset.sum_le_sum (s := Finset.univ) fun z _ => Mask.total_loss (hf z) (hp z) hh0 t
  have ht : 0 ≤ total false g.J (γ*h) := integral_nonneg fun _ =>
    edge_nonneg g.long (by positivity) _ _
  have hr : 0 ≤ rate g α γ h (cellCount d h) :=
    mul_nonneg (mul_nonneg hα.le (div_nonneg ht (by positivity))) (cellCount_nonneg hh0.le)
  have he := Finset.sum_le_sum (s := Finset.univ) fun z _ =>
    Mask.energy (hf z) hv (hp z) hC hb μ
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at he
  unfold lossRate
  linarith [mul_le_mul_of_nonneg_left hn hr]

end QuantumVDW.Corridor
