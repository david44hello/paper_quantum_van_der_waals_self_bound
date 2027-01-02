module

public import QuantumVDW.Localization

/-!
# Normalized pieces of a localized wave
version 0.10

The piece `w z * ψ` has the mass `P z`. These masses are the probabilities of the outcomes `z`. If every `w z` is
symmetric in the particles, then the normalized piece is again a normalized wave of the gas in the same domain. The
mean energy of the normalized pieces is the energy of `ψ` plus `K` times the localization cost. A piece of the mass
zero has the kinetic energy zero, so no piece has to be excluded.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section

namespace QuantumVDW.Localization

open Truncate

variable {d n m : ℕ} {Z : Type*} [Fintype Z]

/-! ## Waves of mass zero -/

/-- The weak derivatives of a component that is zero almost everywhere are zero almost everywhere. -/
lemma grad_ae_zero (ψ : Wave d n m) {σ : Fin m} (h : ∀ᵐ x ∂volume, ψ.val σ x = 0) (i : Fin n) (a : Fin d) :
    ∀ᵐ x ∂volume, ψ.grad σ i a x = 0 := by
  have h1 : LocallyIntegrable (ψ.grad σ i a) volume := (ψ.gradSquare σ i a).locallyIntegrable (by norm_num)
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero h1 fun u hu hcu => ?_
  have h2 := ψ.weak σ i a u hu hcu
  have h3 : (∫ x, ψ.val σ x * ((fderiv ℝ u x (Pi.single i (Pi.single a 1)) : ℝ) : ℂ)) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h] with x hx
    simp [hx]
  rw [h3, neg_zero] at h2
  rw [← h2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Complex.real_smul, mul_comm]

lemma mass_nonneg (ψ : Wave d n m) : 0 ≤ ψ.mass :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

lemma val_ae_zero {ψ : Wave d n m} (h : ψ.mass = 0) (σ : Fin m) : ∀ᵐ x ∂volume, ψ.val σ x = 0 := by
  have h1 : ∫ x, ‖ψ.val σ x‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => integral_nonneg fun _ => by positivity).1 h σ (Finset.mem_univ σ)
  have h2 := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) (Packing.integrable_norm_sq ψ σ)).1 h1
  filter_upwards [h2] with x hx
  simpa using hx

lemma kinetic_eq_zero {ψ : Wave d n m} (h : ψ.mass = 0) : ψ.kinetic = 0 := by
  refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ => ?_
  refine integral_eq_zero_of_ae ?_
  filter_upwards [grad_ae_zero ψ (val_ae_zero h σ) i a] with x hx
  simp [hx]

lemma pair_eq_zero {ψ : Wave d n m} (h : ψ.mass = 0) (v : Pt d → ℝ) : ψ.pair v = 0 := by
  refine Finset.sum_eq_zero fun σ _ => integral_eq_zero_of_ae ?_
  filter_upwards [val_ae_zero h σ] with x hx
  simp [hx]

/-! ## Normalization -/

/-- The wave divided by the square root of its mass. -/
def normalize (ψ : Wave d n m) : Wave d n m := scale (Real.sqrt ψ.mass)⁻¹ ψ

lemma mass_normalize {ψ : Wave d n m} (h : 0 < ψ.mass) : (normalize ψ).mass = 1 := by
  rw [normalize, mass_scale, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

lemma mass_mul_kinetic (ψ : Wave d n m) : ψ.mass * (normalize ψ).kinetic = ψ.kinetic := by
  rcases (mass_nonneg ψ).eq_or_lt with h | h
  · rw [← h, zero_mul, kinetic_eq_zero h.symm]
  · rw [normalize, kinetic_scale, inv_pow, Real.sq_sqrt h.le, mul_inv_cancel_left₀ h.ne']

lemma mass_mul_pair (ψ : Wave d n m) (v : Pt d → ℝ) : ψ.mass * (normalize ψ).pair v = ψ.pair v := by
  rcases (mass_nonneg ψ).eq_or_lt with h | h
  · rw [← h, zero_mul, pair_eq_zero h.symm]
  · rw [normalize, pair_scale, inv_pow, Real.sq_sqrt h.le, mul_inv_cancel_left₀ h.ne']

lemma mass_mul_energy (g : Gas d) (v : Pt d → ℝ) (ψ : Sector g n) :
    ψ.mass * g.energy v (normalize ψ) = g.energy v ψ := by
  rw [Gas.energy, Gas.energy, mul_add, mass_mul_pair, mul_left_comm, mass_mul_kinetic]

variable {w : Z → Position d n → ℝ} {C D : ℝ}

/-- A symmetric factor keeps the statistics, the hard core and the domain. -/
theorem normalized_piece {g : Gas d} {A : Set (Pt d)} {ψ : Sector g n} (hψ : g.normalized A ψ)
    {f : Position d n → ℝ} (hf : Multiplier f C D) (hsymm : ∀ (π : Equiv.Perm (Fin n)) x, f (x ∘ π) = f x)
    (hmass : 0 < (mulSmooth ψ hf).mass) : g.normalized A (normalize (mulSmooth ψ hf)) := by
  refine ⟨mass_normalize hmass, fun σ => ?_, fun π σ => ?_⟩
  · filter_upwards [hψ.2.1 σ] with x hx h0
    have h1 : (f x : ℂ) * ψ.val σ x ≠ 0 := right_ne_zero_of_mul h0
    exact hx (right_ne_zero_of_mul h1)
  · filter_upwards [hψ.2.2 π σ] with x hx
    change _ * ((f (x ∘ π) : ℂ) * ψ.val _ (x ∘ π)) = _ * (_ * ((f x : ℂ) * ψ.val _ x))
    rw [hx, hsymm]; ring

/-- The probabilities of the outcomes add up to one. -/
theorem sum_probability (hw : ∀ z, Multiplier (w z) C D) (hsum : ∀ x, ∑ z, w z x ^ 2 = 1) {g : Gas d}
    {A : Set (Pt d)} {ψ : Sector g n} (hψ : g.normalized A ψ) : ∑ z, (mulSmooth ψ (hw z)).mass = 1 :=
  (sum_mass hw hsum ψ).trans hψ.1

/-- **Proposition 4.2 (b)** in the form of the paper: the kinetic energy is the mean value of the kinetic energies of
the normalized pieces minus the localization cost. -/
theorem kinetic_eq_mean_sub_cost (hw : ∀ z, Multiplier (w z) C D) (hsum : ∀ x, ∑ z, w z x ^ 2 = 1)
    (ψ : Wave d n m) :
    ψ.kinetic = ∑ z, (mulSmooth ψ (hw z)).mass * (normalize (mulSmooth ψ (hw z))).kinetic - cost w ψ := by
  simp only [mass_mul_kinetic]
  rw [sum_kinetic_eq_cost hw hsum]; ring

theorem energy_eq_mean_sub_cost (g : Gas d) (v : Pt d → ℝ) (hw : ∀ z, Multiplier (w z) C D)
    (hsum : ∀ x, ∑ z, w z x ^ 2 = 1) (ψ : Sector g n) (hψ : PairIntegrable ψ v) :
    g.energy v ψ =
      ∑ z, (mulSmooth ψ (hw z)).mass * g.energy v (normalize (mulSmooth ψ (hw z))) - g.K * cost w ψ := by
  simp only [mass_mul_energy]
  rw [sum_energy g v hw hsum ψ hψ]; ring

/-! ## Integrability of the potential energy -/

lemma measurable_interaction {v : Pt d → ℝ} (hv : Measurable v) :
    Measurable (interaction v : Position d n → ℝ) := by
  unfold interaction
  refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
  by_cases hij : i < j
  · simp only [hij, ite_true]
    exact hv.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  · simp only [hij, ite_false]
    exact measurable_const

/-- The hypothesis of `sum_energy` holds for every measurable force of finite range on hard core configurations. -/
theorem pairIntegrable_of_finiteRange {v : Pt d → ℝ} {B R : ℝ} (hv : Packing.FiniteRange v B R) (hm : Measurable v)
    (ψ : Wave d n m) (hψ : ∀ σ, ∀ᵐ x ∂volume, ψ.val σ x ≠ 0 → separated x) : PairIntegrable ψ v := by
  intro σ
  refine ((Packing.integrable_norm_sq ψ σ).const_mul (Packing.siteBound d B R * n)).mono'
    ((measurable_interaction hm).aestronglyMeasurable.mul (Packing.integrable_norm_sq ψ σ).1) ?_
  filter_upwards [hψ σ] with x hx
  by_cases h0 : ψ.val σ x = 0
  · simp [h0]
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖ψ.val σ x‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right (Packing.abs_interaction_le hv (hx h0)) (by positivity)

/-- The mean energy formula for the normalized waves of the gas. -/
theorem normalized_energy (g : Gas d) {v : Pt d → ℝ} {B R : ℝ} (hv : Packing.FiniteRange v B R) (hm : Measurable v)
    (hw : ∀ z, Multiplier (w z) C D) (hsum : ∀ x, ∑ z, w z x ^ 2 = 1) {A : Set (Pt d)} {ψ : Sector g n}
    (hψ : g.normalized A ψ) :
    g.energy v ψ =
      ∑ z, (mulSmooth ψ (hw z)).mass * g.energy v (normalize (mulSmooth ψ (hw z))) - g.K * cost w ψ :=
  energy_eq_mean_sub_cost g v hw hsum ψ <| pairIntegrable_of_finiteRange hv hm ψ fun σ => by
    filter_upwards [hψ.2.1 σ] with x hx h0 using (hx h0).1

end QuantumVDW.Localization
