module

public import QuantumVDW.CellMean

/-!
# Keeping the first copy that covers a block
## version 0.10 — 20261226. A finite list gives disjoint regions. Uncovered sites are vacant, and the construction is valid for every list.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Glue
open Kac GridCut Corridor
variable {d t m n : ℕ} {Ω : Type*} {g : Gas d} {h R : ℝ} {v : Pt d → ℝ}

open Classical in
def won (S : Cell d t → Set Ω) (X : Fin m → Ω) (i : Fin m) :=
  Finset.univ.filter (fun b => first (S b) X i)

def zone (S : Cell d t → Set Ω) (X : Fin m → Ω) (i : Fin m) :=
  (won S X i).image index

@[simp] lemma mem_won {S : Cell d t → Set Ω} {X : Fin m → Ω} {i : Fin m} {b : Cell d t} :
    b ∈ won S X i ↔ first (S b) X i := by simp [won]

@[simp] lemma mem_zone {S : Cell d t → Set Ω} {X : Fin m → Ω} {i : Fin m} {b : Cell d t} :
    index b ∈ zone S X i ↔ first (S b) X i := by
  rw [zone,Finset.mem_image]
  simp only [index_injective.eq_iff,exists_eq_right,mem_won]

lemma zone_disjoint (S : Cell d t → Set Ω) (X : Fin m → Ω) (i j : Fin m) (hn : i ≠ j) :
    Disjoint (zone S X i) (zone S X j) := by
  refine Finset.disjoint_left.mpr fun b hb hc => ?_
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
  exact hn (first_unique (mem_won.mp ha) (mem_zone.mp hc))

lemma zone_sub (S : Cell d t → Set Ω) (X : Fin m → Ω) (i : Fin m) :
    zone S X i ⊆ board d t := Finset.image_subset_image (Finset.subset_univ _)

open Classical in
lemma sum_zone (S : Cell d t → Set Ω) (X : Fin m → Ω) (i : Fin m) (f : Site d → ℝ) :
    ∑ b ∈ zone S X i, f b = ∑ b, if first (S b) X i then f (index b) else 0 := by
  rw [zone,Finset.sum_image index_injective.injOn,won,Finset.sum_filter]

open Classical in
lemma sharp_zone (hh : 0 < h) (hv : IsShortForce v R) {ψ : Sector g n} (hp : Core ψ)
    (μ : ℝ) (S : Cell d t → Set Ω) (X : Fin m → Ω) (i : Fin m) :
    sharp g v μ ψ (region h (zone S X i)) =
      (∑ b, if first (S b) X i then one g μ h ψ (index b) else 0) +
      (∑ b, ∑ c, if first (S b) X i ∧ first (S c) X i
        then two ψ v h (index b) (index c) else 0) / 2 := by
  rw [sharp_eq hh hv hp,sum_zone,sum_zone]
  congr 1
  refine congrArg (· / (2:ℝ)) (Finset.sum_congr rfl fun b _ => ?_)
  by_cases hb : first (S b) X i
  · simp only [hb,ite_true,true_and,sum_zone]
  · simp [hb]

open Classical in
lemma zone_count (hh : 0 < h) (ψ : Sector g n) (S : Cell d t → Set Ω)
    (X : Fin m → Ω) (i : Fin m) (b : Cell d t) :
    sharpCount ψ (region h (zone S X i)) h b =
      if first (S b) X i then population ψ h (index b) else 0 := by
  simp only [sharpCount_eq hh,mem_zone]

open Classical in
lemma gTwo_split (S T : Set Ω) (F : Ω → ℝ) (H : Ω → Ω → ℝ) (X : Fin m → Ω) :
    gTwo S T F H X =
      (∑ i, if first S X i ∧ first T X i then F (X i) else 0) +
      ∑ i, ∑ j, if i ≠ j ∧ first S X i ∧ first T X j then H (X i) (X j) else 0 := by
  rw [gTwo,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let a := if first S X i ∧ first T X i then F (X i) else 0
  have ha : a = ∑ j, if i = j then a else 0 := by simp
  conv_rhs => lhs; change a; rw [ha]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j; simp [a]
  · simp [h]

lemma sum_four {I J A B : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    (f : I → J → A → B → ℝ) :
    (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  exact Finset.sum_comm

end QuantumVDW.Glue
