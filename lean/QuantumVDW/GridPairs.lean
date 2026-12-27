module

public import QuantumVDW.GridStrip
public import QuantumVDW.SplitEnergy
public import QuantumVDW.PackingUniform

/-! # Attraction lost at the interfaces of a grid -/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section

namespace QuantumVDW.GridCut
open Packing Slice

variable {d n t : ℕ} {g : Gas d} {h γ α A : ℝ}

abbrev Cell (d t : ℕ) := Fin d → Fin t

/-- The labeled cell is enlarged by one unit on the upper side along each axis. -/
def Fits (h : ℝ) (z : Cell d t) (x : Pt d) : Prop :=
  ∀ j, (z j).val * h ≤ x j ∧ x j ≤ (z j).val * h + h + 1

lemma cross_near {x : Position d n} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hh : 0 < h)
    {a : Fin n → Cell d t} (loc : ∀ i, Fits h (a i) (x i))
    {i k : Fin n} (hdiff : a i ≠ a k) (hJ : g.J (γ • (x i - x k)) ≠ 0) :
    i ∈ boundary t h γ x := by
  have hs : γ • (x i - x k) ∈ Set.univ.pi (fun _ : Fin d => Icc (-1 : ℝ) 1) :=
    Classical.byContradiction fun h => hJ (g.long.support _ h)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hdiff
  have h1 : γ * (x i j - x k j) ∈ Icc (-1:ℝ) 1 := hs j (mem_univ _)
  have h2 : -(1/γ) ≤ x i j - x k j := by
    rw [← neg_div, div_le_iff₀ hγ]
    linarith [h1.1]
  have h3 : x i j - x k j ≤ 1/γ := by rw [le_div_iff₀ hγ]; linarith [h1.2]
  have h4 : 1 ≤ 1/γ := by rw [le_div_iff₀ hγ]; linarith
  have ht : 2/γ = 1/γ + 1/γ := by ring
  obtain ⟨hi,hi'⟩ := loc i j
  obtain ⟨hk,hk'⟩ := loc k j
  rcases lt_or_gt_of_ne hj with hlt | hlt
  · have he : ((a i j).val : ℝ) + 1 ≤ (a k j).val := by
      exact_mod_cast (show (a i j).val + 1 ≤ (a k j).val from hlt)
    have hx := mul_le_mul_of_nonneg_right he hh.le
    exact mem_boundary j (a k j) (abs_le.mpr ⟨by linarith, by linarith⟩)
  · have he : ((a k j).val : ℝ) + 1 ≤ (a i j).val := by
      exact_mod_cast (show (a k j).val + 1 ≤ (a i j).val from hlt)
    have hx := mul_le_mul_of_nonneg_right he hh.le
    exact mem_boundary j (a i j) (abs_le.mpr ⟨by linarith, by linarith⟩)

lemma cross_row {x : Position d n} (hx : separated x)
    (hφ : ∀ y, 1 ≤ eucl y → 0 ≤ g.φ y) (hA : ∀ y, g.J y ≤ A)
    (hα : 0 < α) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hh : 0 < h)
    {a : Fin n → Cell d t} (loc : ∀ i, Fits h (a i) (x i)) (i : Fin n) :
    -(∑ j : Fin n, if i < j ∧ a i ≠ a j then g.potential α γ (x i - x j) else 0) ≤
      if i ∈ boundary t h γ x then α * kacBound d A else 0 := by
  rw [← Finset.sum_neg_distrib]
  by_cases hB : i ∈ boundary t h γ x
  · rw [ite_eq_left hB]
    have hk := (site_sum_le (finiteRange_kac g.long hA hγ) hx i).trans
      (siteBound_kac_le ((g.long.nonneg 0).trans (hA 0)) hγ hγ1)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hk hα.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : i < j ∧ a i ≠ a j
    · rw [ite_eq_left hj, ite_eq_left hj.1, Gas.potential, mul_assoc]
      linarith [hφ _ (hx _ _ hj.1.ne), mul_le_mul_of_nonneg_left (le_abs_self (γ^d * g.J (γ • (x i-x j)))) hα.le]
    · rw [ite_eq_right hj, neg_zero]
      positivity
  · rw [ite_eq_right hB]
    apply Finset.sum_nonpos
    intro j _
    split_ifs with hj
    · have hz : g.J (γ • (x i - x j)) = 0 :=
        Classical.byContradiction fun hj' => hB (cross_near hγ hγ1 hh loc hj.2 hj')
      rw [Gas.potential,hz,mul_zero,sub_zero]
      exact neg_nonpos.mpr (hφ _ (hx _ _ hj.1.ne))
    · simp

/-- A deterministic upper bound for the lost attraction, uniform in the
number of particles and the number of cells. -/
theorem cut_pair_bound {x : Position d n} (hx : separated x)
    (hφ : ∀ y, 1 ≤ eucl y → 0 ≤ g.φ y) (hA : ∀ y, g.J y ≤ A)
    (hα : 0 < α) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (ht : 1 ≤ t) (hh : γ⁻¹ ≤ h)
    (hc : ∀ i, x i ∈ cube d (t*h))
    {a : Fin n → Cell d t} (loc : ∀ i, Fits h (a i) (x i)) :
    -cutPairs (g.potential α γ) a x ≤
      (d * stripBound d * t^d * (h^(d-1) / γ)) * (α * kacBound d A) := by
  have hh0 := (inv_pos.mpr hγ).trans_le hh
  have hA0 := (g.long.nonneg 0).trans (hA 0)
  have hK : 0 ≤ kacBound d A := by unfold kacBound; positivity
  unfold cutPairs
  rw [← Finset.sum_neg_distrib]
  refine (Finset.sum_le_sum (fun i _ => cross_row hx hφ hA hα hγ hγ1 hh0 loc i)).trans ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_boundary hx ht hc hγ hγ1 hh) (mul_nonneg hα.le hK)

end QuantumVDW.GridCut
