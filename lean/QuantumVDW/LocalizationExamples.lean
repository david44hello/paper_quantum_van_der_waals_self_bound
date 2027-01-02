module

public import QuantumVDW.Localization

/-!
# Examples of the IMS localization formula
version 0.10

For a smooth angle `θ` with a bounded derivative the two functions `cos θ` and `sin θ` satisfy the partition identity.
The localization cost is `∫ |∇θ| ^ 2 |ψ| ^ 2`. For the angle `s * ∑ i, x i b` the cost is exactly `n * s ^ 2 * mass`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section

namespace QuantumVDW.Localization

open Truncate

variable {d n m : ℕ}

/-- The partition into the cosine and the sine of an angle. -/
def angle (θ : Position d n → ℝ) : Bool → Position d n → ℝ
  | true => fun x => Real.cos (θ x)
  | false => fun x => Real.sin (θ x)

lemma angle_sum (θ : Position d n → ℝ) (x : Position d n) : ∑ z, angle θ z x ^ 2 = 1 := by
  rw [Fintype.sum_bool]
  exact Real.cos_sq_add_sin_sq (θ x)

variable {θ : Position d n → ℝ} {D : ℝ}

lemma fderiv_angle_true (hθ : ContDiff ℝ ∞ θ) (x : Position d n) :
    fderiv ℝ (angle θ true) x = -Real.sin (θ x) • fderiv ℝ θ x :=
  fderiv_cos ((hθ.differentiable (by simp)) x)

lemma fderiv_angle_false (hθ : ContDiff ℝ ∞ θ) (x : Position d n) :
    fderiv ℝ (angle θ false) x = Real.cos (θ x) • fderiv ℝ θ x :=
  fderiv_sin ((hθ.differentiable (by simp)) x)

lemma multiplier_angle (hθ : ContDiff ℝ ∞ θ) (hD : ∀ x, ‖fderiv ℝ θ x‖ ≤ D) : ∀ z, Multiplier (angle θ z) 1 D
  | true => ⟨hθ.cos, fun x => Real.abs_cos_le_one _, fun x => by
      rw [fderiv_angle_true hθ, norm_smul, norm_neg, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans (hD x)⟩
  | false => ⟨hθ.sin, fun x => Real.abs_sin_le_one _, fun x => by
      rw [fderiv_angle_false hθ, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans (hD x)⟩

lemma sum_partial_angle (hθ : ContDiff ℝ ∞ θ) (x e : Position d n) :
    ∑ z, fderiv ℝ (angle θ z) x e ^ 2 = fderiv ℝ θ x e ^ 2 := by
  rw [Fintype.sum_bool, fderiv_angle_true hθ, fderiv_angle_false hθ]
  change (-Real.sin (θ x) * fderiv ℝ θ x e) ^ 2 + (Real.cos (θ x) * fderiv ℝ θ x e) ^ 2 = _
  linear_combination fderiv ℝ θ x e ^ 2 * Real.sin_sq_add_cos_sq (θ x)

/-- The cost of the partition into cosine and sine. -/
theorem cost_angle (hθ : ContDiff ℝ ∞ θ) (ψ : Wave d n m) :
    cost (angle θ) ψ = ∑ σ, ∑ i, ∑ a, ∫ x, fderiv ℝ θ x (dir i a) ^ 2 * ‖ψ.val σ x‖ ^ 2 := by
  simp only [cost, sum_partial_angle hθ]

/-- A linear angle has a cost proportional to the mass. -/
theorem cost_linear (T : Position d n →L[ℝ] ℝ) (ψ : Wave d n m) :
    cost (angle T) ψ = (∑ i, ∑ a, T (dir i a) ^ 2) * ψ.mass := by
  rw [cost_angle T.contDiff]
  simp only [ContinuousLinearMap.fderiv, integral_const_mul, Wave.mass, ← Finset.sum_mul, Finset.mul_sum]

/-- The angle `s * ∑ i, x i b`. It is symmetric in the particles. -/
def drift (s : ℝ) (b : Fin d) : Position d n →L[ℝ] ℝ :=
  s • ∑ i : Fin n, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) b).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Pt d) i)

lemma drift_apply (s : ℝ) (b : Fin d) (x : Position d n) : drift s b x = s * ∑ i, x i b := by
  simp [drift]

lemma drift_perm (s : ℝ) (b : Fin d) (x : Position d n) (π : Equiv.Perm (Fin n)) :
    drift s b (x ∘ π) = drift s b x := by
  rw [drift_apply, drift_apply]
  exact congrArg (s * ·) (Equiv.sum_comp π fun i => x i b)

lemma drift_single (s : ℝ) (b : Fin d) (i : Fin n) (a : Fin d) (c : ℝ) :
    drift s b (Pi.single i (Pi.single a c) : Position d n) = if a = b then s * c else 0 := by
  rw [drift_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, Ne.symm hab]

theorem cost_drift (s : ℝ) (b : Fin d) (ψ : Wave d n m) : cost (angle (drift s b)) ψ = n * s ^ 2 * ψ.mass := by
  rw [cost_linear]
  simp [dir, drift_single, ite_pow]

lemma multiplier_drift (s : ℝ) (b : Fin d) (z : Bool) :
    Multiplier (angle (drift s b : Position d n →L[ℝ] ℝ) z) 1 ‖(drift s b : Position d n →L[ℝ] ℝ)‖ :=
  multiplier_angle (ContinuousLinearMap.contDiff _) (fun x => by rw [ContinuousLinearMap.fderiv]) z

/-- The kinetic energy of the two pieces grows by exactly `n * s ^ 2 * mass`. -/
theorem kinetic_drift (s : ℝ) (b : Fin d) (ψ : Wave d n m) :
    (mulSmooth ψ (multiplier_drift s b true)).kinetic + (mulSmooth ψ (multiplier_drift s b false)).kinetic =
      ψ.kinetic + n * s ^ 2 * ψ.mass := by
  rw [← cost_drift s b ψ, ← sum_kinetic_eq_cost (multiplier_drift s b) (angle_sum _) ψ, Fintype.sum_bool]

/-- The partition is not constant. -/
theorem drift_nonconstant {s : ℝ} (hs : s ≠ 0) (b : Fin d) (i : Fin n) :
    ∃ x y : Position d n, angle (drift s b) true x ≠ angle (drift s b) true y := by
  refine ⟨0, Pi.single i (Pi.single b (Real.pi / s)), ?_⟩
  change Real.cos (drift s b (0 : Position d n)) ≠ Real.cos (drift s b (Pi.single i (Pi.single b (Real.pi / s))))
  rw [map_zero, drift_single, ite_eq_left rfl, mul_div_cancel₀ _ hs, Real.cos_zero, Real.cos_pi]
  norm_num

/-- The energy formula for this partition. -/
theorem energy_drift (g : Gas d) (v : Pt d → ℝ) (s : ℝ) (b : Fin d) (ψ : Sector g n) (hψ : PairIntegrable ψ v) :
    ∑ z, g.energy v (mulSmooth ψ (multiplier_drift s b z)) = g.energy v ψ + g.K * (n * s ^ 2 * ψ.mass) := by
  rw [sum_energy g v (multiplier_drift s b) (angle_sum _) ψ hψ, cost_drift]

end QuantumVDW.Localization
