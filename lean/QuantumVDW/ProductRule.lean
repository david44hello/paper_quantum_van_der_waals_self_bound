module

public import Mathlib

/-! # Squared derivatives of product partitions of unity -/

@[expose] public section
open Set Filter Topology
open scoped ContDiff

noncomputable section
namespace QuantumVDW.GridCut

variable {I Z E : Type*} [Fintype I] [DecidableEq I] [Fintype Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def amplitude (u : Z → E → ℝ) (a : I → Z) (x : I → E) := ∏ i, u (a i) (x i)

variable {u : Z → E → ℝ}

theorem smooth_amplitude (hu : ∀ z, ContDiff ℝ ∞ (u z)) (a : I → Z) :
    ContDiff ℝ ∞ (amplitude u a) :=
  contDiff_prod fun i _ => (hu (a i)).comp (by fun_prop : ContDiff ℝ ∞ fun x : I → E => x i)

theorem amplitude_sq (h : ∀ x, ∑ z, u z x ^ 2 = 1) (x : I → E) :
    ∑ a : I → Z, amplitude u a x ^ 2 = 1 := by
  simp only [amplitude, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun i z => u z (x i)^2)]
  simp [h]

theorem amplitude_partial (hu : ∀ z, ContDiff ℝ ∞ (u z)) (a : I → Z) (x : I → E) (i : I) (v : E) :
    fderiv ℝ (amplitude u a) x (Pi.single i v) =
      ∏ j, if j = i then fderiv ℝ (u (a j)) (x j) v else u (a j) (x j) := by
  let P := ∏ j ∈ Finset.univ.erase i, u (a j) (x j)
  have he : (fun t : ℝ => amplitude u a (x + t • (Pi.single i v : I → E))) =
      fun t : ℝ => u (a i) (x i + t • v) * P := by
    funext t
    unfold amplitude
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_same]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
  have ha := (smooth_amplitude hu a).differentiable (by simp) x
  have hb := (hu (a i)).differentiable (by simp) (x i)
  have hc : DifferentiableAt ℝ (fun t : ℝ => u (a i) (x i + t • v)) 0 :=
    ((hu (a i)).comp (by fun_prop :
      ContDiff ℝ ∞ fun t : ℝ => x i + t • v)).differentiable (by simp) 0
  rw [← ha.lineDeriv_eq_fderiv, lineDeriv, he, deriv_mul_const hc]
  rw [← Finset.mul_prod_erase _ (fun j =>
      if j = i then fderiv ℝ (u (a j)) (x j) v else u (a j) (x j)) (Finset.mem_univ i)]
  rw [ite_eq_left rfl, ← hb.lineDeriv_eq_fderiv]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [ite_eq_right (Finset.mem_erase.mp hj).1]

/-- Summing over every assignment leaves only the differentiated factor. -/
theorem sum_sq_partial (hu : ∀ z, ContDiff ℝ ∞ (u z)) (h : ∀ x, ∑ z, u z x ^ 2 = 1)
    (x : I → E) (i : I) (v : E) :
    ∑ a : I → Z, (fderiv ℝ (amplitude u a) x (Pi.single i v))^2 =
      ∑ z, (fderiv ℝ (u z) (x i) v)^2 := by
  simp only [amplitude_partial hu, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun j z =>
    (if j = i then fderiv ℝ (u z) (x j) v else u z (x j))^2)]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji,h]
  · simp

lemma partial_bound (hu : ∀ z, ContDiff ℝ ∞ (u z)) (h : ∀ x, ∑ z, u z x ^ 2 = 1)
    (a : I → Z) (x : I → E) (i : I) (v : E) :
    ‖fderiv ℝ (amplitude u a) x (Pi.single i v)‖ ≤ ‖fderiv ℝ (u (a i)) (x i) v‖ := by
  rw [amplitude_partial hu, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) ?_
  intro j hj
  rw [ite_eq_right (Finset.mem_erase.mp hj).1, Real.norm_eq_abs]
  have h1 := Finset.single_le_sum (f := fun z => u z (x j)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (a j))
  rw [h] at h1
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem amplitude_norm_le (hu : ∀ z, ContDiff ℝ ∞ (u z)) (h : ∀ x, ∑ z, u z x ^ 2 = 1)
    {C : ℝ} (hC : 0 ≤ C) (hd : ∀ z x, ‖fderiv ℝ (u z) x‖ ≤ C)
    (a : I → Z) (x : I → E) :
    ‖fderiv ℝ (amplitude u a) x‖ ≤ Fintype.card I * C := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have he : v = ∑ i, (Pi.single i (v i) : I → E) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [he,map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : I, C * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => (partial_bound hu h a x i (v i)).trans ?_
        exact ((fderiv ℝ (u (a i)) (x i)).le_opNorm (v i)).trans
          (mul_le_mul (hd _ _) (norm_le_pi_norm v i) (norm_nonneg _) hC)
    _ = _ := by simp [mul_assoc]

end QuantumVDW.GridCut
