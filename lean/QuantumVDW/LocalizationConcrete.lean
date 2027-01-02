module

public import QuantumVDW.LocalizationMixture
public import QuantumVDW.LocalizationExamples

/-!
# The localization formula for a normalized one-particle wave
version 0.20

A smooth real function of compact support is a wave of the model. For one particle this gives a normalized wave of every
gas. The partition `cos (s * x b)`, `sin (s * x b)` raises its kinetic energy by exactly `s ^ 2`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section

namespace QuantumVDW.Localization

open Truncate

variable {d n m : ℕ}

lemma memLp_ofReal {f : Position d n → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    MemLp (fun x => (f x : ℂ)) 2 (volume : Measure (Position d n)) :=
  (Complex.continuous_ofReal.comp hf).memLp_of_hasCompactSupport
    (hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero)

/-- Integration by parts for smooth real functions, in the form of the field `Wave.weak`. -/
lemma smooth_weak {f u : Position d n → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hu : ContDiff ℝ ∞ u)
    (hcu : HasCompactSupport u) (e : Position d n) :
    (∫ x, ((fderiv ℝ f x e : ℝ) : ℂ) * (u x : ℂ)) = -(∫ x, (f x : ℂ) * ((fderiv ℝ u x e : ℝ) : ℂ)) := by
  have h1 : ∫ x, f x * fderiv ℝ u x e = -∫ x, fderiv ℝ f x e * u x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (((continuous_partial hf e).mul hu.continuous).integrable_of_hasCompactSupport hcu.mul_left)
      ((hf.continuous.mul (continuous_partial hu e)).integrable_of_hasCompactSupport hc.mul_right)
      ((hf.continuous.mul hu.continuous).integrable_of_hasCompactSupport hc.mul_right)
      (fun x _ => hf.differentiable (by simp) x) (fun x _ => hu.differentiable (by simp) x)
  simp only [← Complex.ofReal_mul]
  rw [integral_complex_ofReal, integral_complex_ofReal, ← Complex.ofReal_neg, h1, neg_neg]

/-- A smooth real function of compact support, the same for all spins, with its classical derivatives. -/
def smoothWave {f : Position d n → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Wave d n m where
  val _ x := (f x : ℂ)
  grad _ i a x := ((fderiv ℝ f x (dir i a) : ℝ) : ℂ)
  square _ := memLp_ofReal hf.continuous hc
  gradSquare _ _ _ := memLp_ofReal (continuous_partial hf _) (hc.fderiv_apply ℝ _)
  weak _ i a _ hu hcu := smooth_weak hf hc hu hcu (dir i a)

/-- The smooth cutoff function of the origin as a wave. -/
def bumpWave (d n m : ℕ) : Wave d n m := smoothWave contDiff_bump hasCompactSupport_bump

lemma bumpWave_mass_pos (hm : 0 < m) : 0 < (bumpWave d n m).mass := by
  refine (mass_nonneg _).lt_of_ne' fun h => ?_
  have h1 : (bump : Position d n → ℝ) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [val_ae_zero h ⟨0, hm⟩] with x hx
    exact Complex.ofReal_eq_zero.1 hx
  have h2 := (Continuous.ae_eq_iff_eq volume contDiff_bump.continuous continuous_const).1 h1
  have h3 := congrFun h2 0
  rw [bump_zero] at h3
  exact one_ne_zero h3

/-- The normalized one-particle wave. -/
def particle (g : Gas d) : Sector g 1 := normalize (bumpWave d 1 (g.spin ^ 1))

/-- A normalized one-particle wave exists for every gas. -/
theorem normalized_particle (g : Gas d) : g.normalized univ (particle g) := by
  refine ⟨mass_normalize (bumpWave_mass_pos (pow_pos g.spin_pos 1)), fun σ => ?_, fun π σ => ?_⟩
  · exact Eventually.of_forall fun x _ => ⟨fun i j hij => (hij (Subsingleton.elim i j)).elim, fun i => mem_univ _⟩
  · have hπ : π = 1 := Subsingleton.elim _ _
    subst hπ
    refine Eventually.of_forall fun x => ?_
    cases g.statistics <;> simp [Statistics.character]

/-- The pieces of this wave have together exactly `s ^ 2` more kinetic energy. -/
theorem particle_kinetic (g : Gas d) (s : ℝ) (b : Fin d) :
    ∑ z, (mulSmooth (particle g) (multiplier_drift s b z)).kinetic = (particle g).kinetic + s ^ 2 := by
  rw [sum_kinetic_eq_cost (multiplier_drift s b) (angle_sum _), cost_drift, (normalized_particle g).1]
  simp

/-- For `s ≠ 0` the localization cost of this normalized wave is positive. -/
theorem particle_kinetic_lt (g : Gas d) {s : ℝ} (hs : s ≠ 0) (b : Fin d) :
    (particle g).kinetic < ∑ z, (mulSmooth (particle g) (multiplier_drift s b z)).kinetic := by
  rw [particle_kinetic]
  have : 0 < s ^ 2 := by positivity
  linarith

/-! ## An example with positive conditional probabilities -/

lemma fderiv_sigmoid (T : Position d n →L[ℝ] ℝ) (x : Position d n) :
    fderiv ℝ (fun y => Real.sigmoid (T y)) x = (Real.sigmoid (T x) * (1 - Real.sigmoid (T x))) • T :=
  ((Real.hasDerivAt_sigmoid (T x)).comp_hasFDerivAt x T.hasFDerivAt).fderiv

/-- The logistic function of a linear function satisfies all conditions of `Outcome`. -/
lemma outcome_sigmoid (T : Position d n →L[ℝ] ℝ) : Outcome (fun x => Real.sigmoid (T x)) ‖T‖ where
  smooth := (contDiff_sigmoid.of_le le_top).comp T.contDiff
  pos_or_zero := Or.inl fun _ => Real.sigmoid_pos _
  le_one _ := Real.sigmoid_le_one _
  slope x := by
    have h1 := Real.sigmoid_nonneg (T x)
    have h2 := Real.sigmoid_le_one (T x)
    rw [fderiv_sigmoid, norm_smul, Real.norm_of_nonneg (mul_nonneg h1 (sub_nonneg.2 h2)), mul_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h1 (by linarith)) (norm_nonneg _)

/-- The two logistic functions of `T` and `-T`. -/
def logistic (T : Position d n →L[ℝ] ℝ) : Bool → Position d n → ℝ
  | true => fun x => Real.sigmoid (T x)
  | false => fun x => Real.sigmoid ((-T) x)

lemma outcome_logistic (T : Position d n →L[ℝ] ℝ) : ∀ z, Outcome (logistic T z) ‖T‖
  | true => outcome_sigmoid T
  | false => norm_neg T ▸ outcome_sigmoid (-T)

lemma logistic_sum (T : Position d n →L[ℝ] ℝ) (x : Position d n) : ∑ z, logistic T z x = 1 := by
  rw [Fintype.sum_bool]
  change Real.sigmoid (T x) + Real.sigmoid (-(T x)) = 1
  rw [Real.sigmoid_neg]; ring

/-- The formula with `χ = P ^ (1/2)` for the two logistic probabilities. -/
theorem kinetic_logistic (T : Position d n →L[ℝ] ℝ) (ψ : Wave d n m) :
    ∑ z, (mulSmooth ψ ((outcome_logistic T z).multiplier (norm_nonneg T))).kinetic =
      ψ.kinetic + ∑ σ, ∑ i, ∑ a,
        ∫ x, (∑ z, fderiv ℝ (logistic T z) x (dir i a) ^ 2 / (4 * logistic T z x)) * ‖ψ.val σ x‖ ^ 2 :=
  sum_kinetic_outcome (norm_nonneg T) (outcome_logistic T) (logistic_sum T) ψ

/-! ## The forces of the gas -/

lemma measurable_potential (g : Gas d) (α γ : ℝ) : Measurable (g.potential α γ) :=
  g.short.measurable.sub ((g.long.measurable.comp (measurable_const_smul γ)).const_mul _)

/-- The mean energy formula for the forces `φ - α γ ^ d J (γ x)` of the gas. -/
theorem potential_energy {Z : Type*} [Fintype Z] (g : Gas d) (α : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {w : Z → Position d n → ℝ} {C D : ℝ} (hw : ∀ z, Multiplier (w z) C D) (hsum : ∀ x, ∑ z, w z x ^ 2 = 1)
    {A : Set (Pt d)} {ψ : Sector g n} (hψ : g.normalized A ψ) :
    g.energy (g.potential α γ) ψ =
      ∑ z, (mulSmooth ψ (hw z)).mass * g.energy (g.potential α γ) (normalize (mulSmooth ψ (hw z))) -
        g.K * cost w ψ := by
  obtain ⟨B, R, h⟩ := Packing.finiteRange_potential g α hγ
  exact normalized_energy g h (measurable_potential g α γ) hw hsum hψ

end QuantumVDW.Localization
