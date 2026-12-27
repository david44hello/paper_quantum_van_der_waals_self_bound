module

public import QuantumVDW.Forces

/-!
# Smooth approximation of a distance function
## version 0.10 — 20261226. Smoothing the distance to the complement changes it by at most one and keeps its Lipschitz constant.
-/

@[expose] public section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped Topology ContDiff Convolution
noncomputable section
namespace QuantumVDW.Corridor
variable {d : ℕ}

def bump (d : ℕ) : ContDiffBump (0 : Pt d) := ⟨1/2,1,by norm_num,by norm_num⟩

def smoothDist (D : Set (Pt d)) : Pt d → ℝ :=
  (bump d).normed volume ⋆[lsmul ℝ ℝ,volume] (fun x => infDist x Dᶜ)

lemma smoothDist_smooth (D : Set (Pt d)) : ContDiff ℝ ∞ (smoothDist D) :=
  (bump d).hasCompactSupport_normed.contDiff_convolution_left _
    (bump d).contDiff_normed (lipschitz_infDist_pt Dᶜ).continuous.locallyIntegrable

lemma smoothDist_close (D : Set (Pt d)) (x : Pt d) :
    |smoothDist D x - infDist x Dᶜ| ≤ 1 := by
  rw [← Real.dist_eq]
  refine ContDiffBump.dist_normed_convolution_le (φ := bump d)
    (lipschitz_infDist_pt Dᶜ).continuous.aestronglyMeasurable ?_
  intro y hy
  have h : dist y x < 1 := hy
  simpa using ((lipschitz_infDist_pt Dᶜ).dist_le_mul y x).trans (by simpa using h.le :
    ((1 : NNReal) : ℝ) * dist y x ≤ 1)

lemma smoothDist_lip (D : Set (Pt d)) : LipschitzWith 1 (smoothDist D) := by
  let f := fun x => infDist x Dᶜ
  let φ := bump d
  let a := φ.normed volume
  have hi : Integrable a := φ.integrable_normed
  have he : ConvolutionExists a f (lsmul ℝ ℝ) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right _
      hi.locallyIntegrable (lipschitz_infDist_pt Dᶜ).continuous
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one,one_mul,dist_eq_norm_sub]
  change ‖(a ⋆[lsmul ℝ ℝ, volume] f) x - (a ⋆[lsmul ℝ ℝ, volume] f) y‖ ≤ _
  rw [convolution_def, convolution_def,← integral_sub (he x).integrable (he y).integrable]
  refine (norm_integral_le_of_norm_le (hi.mul_const (dist x y)) ?_).trans_eq ?_
  · refine .of_forall fun z => ?_
    simp only [lsmul_apply,smul_eq_mul,← mul_sub,norm_mul]
    have hz : 0 ≤ a z := φ.nonneg_normed z
    rw [Real.norm_of_nonneg hz,← dist_eq_norm_sub]
    refine mul_le_mul_of_nonneg_left ?_ hz
    simpa [f] using (lipschitz_infDist_pt Dᶜ).dist_le_mul (x-z) (y-z)
  · rw [integral_mul_const,show ∫ z, a z = 1 from φ.integral_normed,one_mul]

lemma smoothDist_derivative (D : Set (Pt d)) (x : Pt d) :
    ‖fderiv ℝ (smoothDist D) x‖ ≤ 1 := by
  simpa using norm_fderiv_le_of_lipschitz (x₀ := x) ℝ (smoothDist_lip D)

end QuantumVDW.Corridor
