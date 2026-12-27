module

public import Mathlib
public import QuantumVDW.Truncate
public import QuantumVDW.Examples

/-!
# Tests of the localization
version 0.10

A Gaussian wave of one particle is normalized and is not zero at any point of the space. The theorem gives a wave in a
bounded region with almost the same energy.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section

namespace QuantumVDW.Truncate

variable {d n m : ℕ}

/-- A smooth real function with square integrable partial derivatives gives a wave. -/
def ofSmooth (m : ℕ) (f : Position d n → ℝ) (hf : ContDiff ℝ ∞ f) (h2 : MemLp f 2 volume)
    (hd : ∀ i a, MemLp (fun x => fderiv ℝ f x (dir i a)) 2 volume) : Wave d n m where
  val _ x := (f x : ℂ)
  grad _ i a x := ((fderiv ℝ f x (dir i a) : ℝ) : ℂ)
  square _ := h2.ofReal
  gradSquare _ i a := (hd i a).ofReal
  weak _ i a u hu hcu := by
    have hdu : HasCompactSupport fun x => fderiv ℝ u x (dir i a) := hcu.fderiv_apply ℝ _
    have mu : MemLp u 2 (volume : Measure (Position d n)) := hu.continuous.memLp_of_hasCompactSupport hcu
    have mdu : MemLp (fun x => fderiv ℝ u x (dir i a)) 2 (volume : Measure (Position d n)) :=
      (continuous_partial hu _).memLp_of_hasCompactSupport hdu
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f) (g := u) (v := dir i a)
      ((hd i a).integrable_mul mu) (h2.integrable_mul mdu) (h2.integrable_mul mu)
      (fun x _ => (hf.differentiable (by simp)).differentiableAt)
      (fun x _ => (hu.differentiable (by simp)).differentiableAt)
    simp only [← Complex.ofReal_mul, integral_complex_ofReal]
    rw [← Complex.ofReal_neg, h, neg_neg]

def gauss (x : Position d n) : ℝ := Real.exp (-radiusSq x)

lemma contDiff_radiusSq : ContDiff ℝ ∞ (radiusSq : Position d n → ℝ) := by
  unfold radiusSq; fun_prop

lemma contDiff_gauss : ContDiff ℝ ∞ (gauss : Position d n → ℝ) := Real.contDiff_exp.comp contDiff_radiusSq.neg

lemma integrable_gauss : Integrable (gauss : Position d n → ℝ) := by
  have h1 : Integrable fun s : ℝ => Real.exp (-s ^ 2) := by simpa using integrable_exp_neg_mul_sq one_pos
  have h2 : Integrable fun y : Pt d => ∏ a, Real.exp (-(y a) ^ 2) :=
    Integrable.fintype_prod (f := fun _ s => Real.exp (-s ^ 2)) fun _ => h1
  have h3 : Integrable fun x : Position d n => ∏ i, ∏ a, Real.exp (-(x i a) ^ 2) :=
    Integrable.fintype_prod (f := fun _ (y : Pt d) => ∏ a, Real.exp (-(y a) ^ 2)) fun _ => h2
  refine h3.congr (Eventually.of_forall fun x => ?_)
  simp only [gauss, radiusSq, ← Real.exp_sum, Finset.sum_neg_distrib]

lemma radiusSq_nonneg (x : Position d n) : 0 ≤ radiusSq x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma memLp_of_sq_le {f : Position d n → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, f x ^ 2 ≤ C * gauss x) :
    MemLp f 2 volume := by
  refine (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 ?_
  refine (integrable_gauss.const_mul C).mono' (hf.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hC x

lemma partial_gauss (x : Position d n) (i : Fin n) (a : Fin d) :
    fderiv ℝ (gauss : Position d n → ℝ) x (dir i a) = -(2 * x i a) * gauss x := by
  have h1 : HasFDerivAt (gauss : Position d n → ℝ) (fderiv ℝ gauss x) x :=
    (contDiff_gauss.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => gauss (x + s • dir i a)) (fderiv ℝ gauss x (dir i a)) 0 :=
    h1.hasLineDerivAt (dir i a)
  have h3 : ∀ s : ℝ, radiusSq (x + s • dir i a) = radiusSq x + (2 * x i a * s + s ^ 2) := by
    intro s
    have h4 : ∀ j b, (x + s • dir i a) j b ^ 2 = x j b ^ 2 + if j = i then (if b = a then 2 * x i a * s + s ^ 2 else 0) else 0 := by
      intro j b
      by_cases hj : j = i
      · subst hj
        by_cases hb : b = a
        · subst hb; simp [dir]; ring
        · simp [dir, hb]
      · simp [dir, hj]
    simp only [radiusSq, h4, Finset.sum_add_distrib]
    simp
  have h5 : HasDerivAt (fun s : ℝ => gauss (x + s • dir i a)) (-(2 * x i a) * gauss x) 0 := by
    simp only [gauss, h3]
    have h6 : HasDerivAt (fun s : ℝ => -(radiusSq x + (2 * x i a * s + s ^ 2))) (-(2 * x i a)) 0 := by
      have := ((((hasDerivAt_id (0:ℝ)).const_mul (2 * x i a)).add (hasDerivAt_pow 2 (0:ℝ))).const_add (radiusSq x)).neg
      exact HasDerivAt.congr_deriv (f := fun s : ℝ => -(radiusSq x + (2 * x i a * s + s ^ 2))) this (by simp)
    have h7 := h6.exp
    simpa [mul_comm] using h7
  exact h2.unique h5

lemma gauss_pos (x : Position d n) : 0 < gauss x := Real.exp_pos _

lemma memLp_gauss : MemLp (gauss : Position d n → ℝ) 2 volume := by
  refine memLp_of_sq_le (C := 1) contDiff_gauss.continuous fun x => ?_
  have h1 : gauss x ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (radiusSq_nonneg x))
  nlinarith [gauss_pos x]

lemma memLp_partial_gauss (i : Fin n) (a : Fin d) :
    MemLp (fun x : Position d n => fderiv ℝ (gauss : Position d n → ℝ) x (dir i a)) 2 volume := by
  refine memLp_of_sq_le (C := 4) (continuous_partial contDiff_gauss _) fun x => ?_
  have h1 : x i a ^ 2 * gauss x ≤ 1 := by
    have h2 : x i a ^ 2 ≤ Real.exp (radiusSq x) := by
      linarith [sq_le_radiusSq x i a, Real.add_one_le_exp (radiusSq x)]
    calc x i a ^ 2 * gauss x ≤ Real.exp (radiusSq x) * gauss x := mul_le_mul_of_nonneg_right h2 (gauss_pos x).le
      _ = 1 := by rw [gauss, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [partial_gauss]
  calc (-(2 * x i a) * gauss x) ^ 2 = 4 * (x i a ^ 2 * gauss x) * gauss x := by ring
    _ ≤ 4 * gauss x := by nlinarith [gauss_pos x]

/-- The Gaussian wave with the same value for every spin configuration. -/
def gaussWave (d n m : ℕ) : Wave d n m := ofSmooth m gauss contDiff_gauss memLp_gauss memLp_partial_gauss

lemma mass_gaussWave_pos (hm : 0 < m) : 0 < (gaussWave d n m).mass := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine Finset.sum_pos (fun σ _ => ?_) Finset.univ_nonempty
  rw [integral_pos_iff_support_of_nonneg (fun _ => by positivity) (Packing.integrable_norm_sq _ σ)]
  have h1 : (Function.support fun x => ‖(gaussWave d n m).val σ x‖ ^ 2) = univ := by
    refine eq_univ_of_forall fun x => ?_
    have h2 : (gaussWave d n m).val σ x ≠ 0 := Complex.ofReal_ne_zero.2 (gauss_pos x).ne'
    simpa using h2
  rw [h1]
  exact Measure.measure_univ_pos.2 (NeZero.ne _)

/-- One particle in the whole space, for every gas. -/
def oneParticle (g : Gas d) : Sector g 1 :=
  scale (Real.sqrt (gaussWave d 1 (g.spin ^ 1)).mass)⁻¹ (gaussWave d 1 (g.spin ^ 1))

theorem oneParticle_normalized (g : Gas d) : g.normalized univ (oneParticle g) := by
  have h0 := mass_gaussWave_pos (d := d) (n := 1) (pow_pos g.spin_pos 1)
  refine ⟨?_, fun σ => Eventually.of_forall fun x _ => ⟨fun i j hij => (hij (Subsingleton.elim i j)).elim, fun _ => mem_univ _⟩,
    fun π σ => Eventually.of_forall fun x => ?_⟩
  · rw [oneParticle, mass_scale, inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']
  · rw [Subsingleton.elim π 1]
    cases h : g.statistics <;> simp [Statistics.character]

/-- This wave is not localized. -/
theorem oneParticle_ne_zero (g : Gas d) (σ : Fin (g.spin ^ 1)) (x : Position d 1) : (oneParticle g).val σ x ≠ 0 := by
  have h0 := mass_gaussWave_pos (d := d) (n := 1) (pow_pos g.spin_pos 1)
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 h0).ne')) ?_
  exact Complex.ofReal_ne_zero.2 (gauss_pos x).ne'

/-- The theorem for one hard sphere with the scaled square well, for bosons and fermions. -/
theorem localized_example (s : Statistics) (T : ℝ) (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ L > 0, ∃ χ : Sector (hardSpheres s T hT) 1, (hardSpheres s T hT).normalized {x | ∀ j, |x j| < L} χ ∧
      (hardSpheres s T hT).energy ((hardSpheres s T hT).potential 1 (1/4)) χ <
        (hardSpheres s T hT).energy ((hardSpheres s T hT).potential 1 (1/4)) (oneParticle _) + ε := by
  obtain ⟨B, R, hv⟩ := Packing.finiteRange_potential (hardSpheres s T hT) 1 (γ := 1/4) (by norm_num)
  exact exists_bounded_wave _ hv _ (oneParticle_normalized _) ε hε

/-! The cutoff with the parameter `1/2` for two particles in the plane. -/

example : cutoff (1/2) (![![1, 1], ![1, 0]] : Position 2 2) = 1 :=
  cutoff_eq_one (by norm_num [radiusSq, Fin.sum_univ_succ])

example : cutoff (1/2) (![![5, 0], ![0, 0]] : Position 2 2) = 0 := by
  by_contra h
  have h1 := abs_lt_of_cutoff (by norm_num) h 0 0
  norm_num at h1

end QuantumVDW.Truncate
