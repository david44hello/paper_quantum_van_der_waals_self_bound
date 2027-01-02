module

public import QuantumVDW.SampleField

/-!
# Derivative bounds for averages of smooth counts
## version 0.10 — 20261226. A particle contributes to the slope at one cell at most. A cell contains at most the hard-core packing count.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Walls
open Kac Corridor Truncate Packing
variable {d n : ℕ} {B h A : ℝ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

def slope (hB : ProfileBound B) (h : ℝ) (s : Site d) (x : Pt d) (p : Fin d) :=
  fderiv ℝ (probe hB h s) x (Pi.single p 1)

lemma slope_bound (hB : ProfileBound B) (h : ℝ) (s : Site d) (x : Pt d) (p : Fin d) :
    |slope hB h s x p| ≤ 2*B := by
  unfold slope
  rw [← Real.norm_eq_abs]
  refine ((fderiv ℝ _ _).le_opNorm _).trans ?_
  have hn : ‖(Pi.single p 1 : Pt d)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    by_cases hi : i = p <;> simp [hi]
  exact (mul_le_of_le_one_right (norm_nonneg _) hn).trans (probe_slope hB h s x)

lemma one_site (hB : ProfileBound B) (hh : 0 < h) {s : J → Site d} (hi : Function.Injective s)
    (x : Pt d) (p : Fin d) : ∑ j, |slope hB h (s j) x p| ≤ 2*B := by
  classical
  by_cases he : ∃ j, x ∈ box h (s j)
  · obtain ⟨j,hj⟩ := he
    rw [Finset.sum_eq_single j]
    · exact slope_bound _ _ _ _ _
    · intro i _ hn
      have h0 : x ∉ box h (s i) := fun hx => hn (hi
        (((mem_box hh).mp hx).symm.trans ((mem_box hh).mp hj)))
      simp [slope,probe_flat hB h0]
    · simp
  · push Not at he
    have hz (j : J) : slope hB h (s j) x p = 0 := by
      simp [slope,probe_flat hB (he j)]
    simp only [hz,abs_zero,Finset.sum_const_zero]
    exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hB.1

lemma one_cell (hB : ProfileBound B) (hh : 0 < h) (b : Site d)
    {x : Position d n} (hx : separated x) :
    (∑ l, ∑ p, |slope hB h b (x l) p|) ≤ cellCount d h * (d * (2*B)) := by
  have he : (∑ l ∈ occupants h b x, ∑ p, |slope hB h b (x l) p|) =
      ∑ l, ∑ p, |slope hB h b (x l) p| := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have h0 : x i ∉ box h b := fun hz => hi (mem_selected.mpr hz)
    simp [slope,probe_flat hB h0]
  rw [← he]
  have hb := hB.1
  calc _ ≤ ∑ _l ∈ occupants h b x, ∑ _p : Fin d, 2*B := Finset.sum_le_sum fun _ _ =>
          Finset.sum_le_sum fun _ _ => slope_bound _ _ _ _ _
    _ ≤ _ := by
          simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
          exact mul_le_mul_of_nonneg_right (Glue.number_cap hh b hx) (by positivity)

omit [DecidableEq I] in
theorem sample_budget (hB : ProfileBound B) (hh : 0 < h) {s : J → Site d} (hi : Function.Injective s)
    (a : I → J → ℝ) (u : I → ℝ) (ha : 0 ≤ A)
    (hcol : ∀ j, ∑ i, |a i j| ≤ A) (hrow : ∀ i, ∑ j, |a i j| ≤ A)
    {x : Position d n} (hx : separated x) :
    budget (readout hB h s a u) (A*(2*B)) (A*(cellCount d h * (d * (2*B)))) x := by
  have he (l p i) :
      |fderiv ℝ (readout hB h s a u) x (dir l p) i| ≤
      ∑ j, |a i j| * |slope hB h (s j) (x l) p| := by
    rw [readout_dir]
    simp only [← abs_mul,slope]
    exact Finset.abs_sum_le_sum_abs _ _
  have hb := hB.1
  constructor
  · intro l p
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => he l p i).trans ?_
    rw [Finset.sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_site hB hh hi (x l) p) ha)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hcol _) (abs_nonneg _)
  · intro i
    refine (Finset.sum_le_sum (s := Finset.univ) fun l _ =>
      Finset.sum_le_sum (s := Finset.univ) fun p _ => he l p i).trans ?_
    conv_lhs =>
      enter [2,l]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    have hc := cellCount_nonneg (d := d) hh.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hrow i) (by positivity))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (one_cell hB hh (s j) hx) (abs_nonneg _)

end QuantumVDW.Walls
