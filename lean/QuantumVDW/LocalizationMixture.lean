module

public import QuantumVDW.LocalizationStates

/-!
# Proposition 4.2 (b) for density matrices of finite rank, with `χ = P ^ (1/2)`
version 0.10

The first part shows that the square root of a conditional probability `P` is an admissible factor if `P` is smooth and
either zero everywhere or positive everywhere, with `|∇P| ≤ D * P`. The second part proves the formula for a `Mixture`:
the kinetic energy is the mean value of the kinetic energies of the measured states minus the localization cost.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section

namespace QuantumVDW.Localization

open Truncate

variable {d n m : ℕ} {Z : Type*} [Fintype Z]

/-! ## Square roots of conditional probabilities -/

/-- A conditional probability as a function of the positions. -/
structure Outcome (P : Position d n → ℝ) (D : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ P
  pos_or_zero : (∀ x, 0 < P x) ∨ ∀ x, P x = 0
  le_one : ∀ x, P x ≤ 1
  slope : ∀ x, ‖fderiv ℝ P x‖ ≤ D * P x

variable {P : Position d n → ℝ} {D : ℝ}

lemma Outcome.nonneg (hP : Outcome P D) (x : Position d n) : 0 ≤ P x := by
  rcases hP.pos_or_zero with h | h
  · exact (h x).le
  · exact (h x).ge

lemma fderiv_sqrt_of_pos (hP : Outcome P D) (h : ∀ x, 0 < P x) (x : Position d n) :
    fderiv ℝ (fun y => Real.sqrt (P y)) x = (1 / (2 * Real.sqrt (P x))) • fderiv ℝ P x :=
  (((hP.smooth.differentiable (by simp)) x).hasFDerivAt.sqrt (h x).ne').fderiv

lemma Outcome.multiplier (hP : Outcome P D) (hD : 0 ≤ D) : Multiplier (fun x => Real.sqrt (P x)) 1 (D / 2) := by
  rcases hP.pos_or_zero with h | h
  · refine ⟨hP.smooth.sqrt fun x => (h x).ne', fun x => ?_, fun x => ?_⟩
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.2 (hP.le_one x)
    · have hs : 0 < Real.sqrt (P x) := Real.sqrt_pos.2 (h x)
      have hs1 : Real.sqrt (P x) ≤ 1 := Real.sqrt_le_one.2 (hP.le_one x)
      rw [fderiv_sqrt_of_pos hP h, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc 1 / (2 * Real.sqrt (P x)) * ‖fderiv ℝ P x‖ ≤ 1 / (2 * Real.sqrt (P x)) * (D * P x) :=
            mul_le_mul_of_nonneg_left (hP.slope x) (by positivity)
        _ = 1 / (2 * Real.sqrt (P x)) * (D * Real.sqrt (P x) ^ 2) := by rw [Real.sq_sqrt (h x).le]
        _ = D / 2 * Real.sqrt (P x) := by field_simp
        _ ≤ D / 2 := mul_le_of_le_one_right (by positivity) hs1
  · have h0 : (fun x => Real.sqrt (P x)) = fun _ => 0 := by
      funext x; rw [h x, Real.sqrt_zero]
    rw [h0]
    exact ⟨contDiff_const, fun _ => by simp, fun _ => by simpa using div_nonneg hD zero_le_two⟩

/-- `|∂ P ^ (1/2)| ^ 2 = |∂ P| ^ 2 / (4 P)`. For `P = 0` both sides are zero. -/
lemma Outcome.partial_sqrt_sq (hP : Outcome P D) (x e : Position d n) :
    fderiv ℝ (fun y => Real.sqrt (P y)) x e ^ 2 = fderiv ℝ P x e ^ 2 / (4 * P x) := by
  rcases hP.pos_or_zero with h | h
  · rw [fderiv_sqrt_of_pos hP h]
    change (1 / (2 * Real.sqrt (P x)) * fderiv ℝ P x e) ^ 2 = _
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (h x).le]
    ring
  · have h0 : P = fun _ => 0 := funext h
    simp [h0]

/-- The localization formula for the factors `χ = P ^ (1/2)` of the paper. -/
theorem sum_kinetic_outcome {Q : Z → Position d n → ℝ} (hD : 0 ≤ D) (hQ : ∀ z, Outcome (Q z) D)
    (hsum : ∀ x, ∑ z, Q z x = 1) (ψ : Wave d n m) :
    ∑ z, (mulSmooth ψ ((hQ z).multiplier hD)).kinetic =
      ψ.kinetic + ∑ σ, ∑ i, ∑ a, ∫ x, (∑ z, fderiv ℝ (Q z) x (dir i a) ^ 2 / (4 * Q z x)) * ‖ψ.val σ x‖ ^ 2 := by
  have h1 : ∀ x, ∑ z, Real.sqrt (Q z x) ^ 2 = 1 := fun x => by
    rw [← hsum x]
    exact Finset.sum_congr rfl fun z _ => Real.sq_sqrt ((hQ z).nonneg x)
  rw [sum_kinetic (fun z => (hQ z).multiplier hD) h1 ψ]
  simp only [(hQ _).partial_sqrt_sq]

/-! ## Density matrices of finite rank -/

variable {g : Gas d} {L : ℝ} {w : ∀ n : ℕ, Z → Position d n → ℝ} {B E : ℕ → ℝ}

/-- The kinetic energy of the state, with the factor `K`. -/
def kineticEnergy (mix : Mixture g L) : ℝ := g.K * ∑ k, ∑ ψ ∈ mix.family k, mix.weight k ψ * ψ.kinetic

/-- The probability of the outcome `z`. -/
def probability (mix : Mixture g L) (hw : ∀ n z, Multiplier (w n z) (B n) (E n)) (z : Z) : ℝ :=
  ∑ k, ∑ ψ ∈ mix.family k, mix.weight k ψ * (mulSmooth ψ (hw k z)).mass

/-- The kinetic energy of the measured state `χ ω χ / P`, with the factor `K`. -/
def measuredKinetic (mix : Mixture g L) (hw : ∀ n z, Multiplier (w n z) (B n) (E n)) (z : Z) : ℝ :=
  (probability mix hw z)⁻¹ * (g.K * ∑ k, ∑ ψ ∈ mix.family k, mix.weight k ψ * (mulSmooth ψ (hw k z)).kinetic)

/-- The number `𝓜` of the paper. -/
def measurementCost (mix : Mixture g L) (w : ∀ n : ℕ, Z → Position d n → ℝ) : ℝ :=
  g.K * ∑ k, ∑ ψ ∈ mix.family k, mix.weight k ψ * cost (w k) ψ

lemma measurementCost_nonneg (mix : Mixture g L) : 0 ≤ measurementCost mix w :=
  mul_nonneg g.kinetic_pos.le <| Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun ψ hψ =>
    mul_nonneg (mix.nonneg k ψ hψ) (cost_nonneg _ _)

theorem sum_probability_mixture (mix : Mixture g L) (hw : ∀ n z, Multiplier (w n z) (B n) (E n))
    (hsum : ∀ n x, ∑ z, w n z x ^ 2 = 1) : ∑ z, probability mix hw z = 1 := by
  unfold probability
  rw [Finset.sum_comm, ← mix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ψ hψ => ?_
  rw [← Finset.mul_sum, sum_mass (hw k) (hsum k), (mix.vectors k ψ hψ).1, mul_one]

omit [Fintype Z] in
lemma probability_mul_measured(mix : Mixture g L) (hw : ∀ n z, Multiplier (w n z) (B n) (E n)) (z : Z) :
    probability mix hw z * measuredKinetic mix hw z =
      g.K * ∑ k, ∑ ψ ∈ mix.family k, mix.weight k ψ * (mulSmooth ψ (hw k z)).kinetic := by
  by_cases h : probability mix hw z = 0
  · have h0 : ∀ k, ∀ ψ ∈ mix.family k, 0 ≤ mix.weight k ψ * (mulSmooth ψ (hw k z)).mass := fun k ψ hψ =>
      mul_nonneg (mix.nonneg k ψ hψ) (mass_nonneg _)
    have h1 : ∀ k, ∀ ψ ∈ mix.family k, mix.weight k ψ * (mulSmooth ψ (hw k z)).kinetic = 0 := fun k ψ hψ => by
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Finset.sum_nonneg (h0 k)).1 h k (Finset.mem_univ k)
      rcases mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg (h0 k)).1 h2 ψ hψ) with h3 | h3
      · rw [h3, zero_mul]
      · rw [kinetic_eq_zero h3, mul_zero]
    rw [h, zero_mul, Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero (h1 k), mul_zero]
  · rw [measuredKinetic, mul_inv_cancel_left₀ h]

/-- **Proposition 4.2 (b)** for a density matrix of finite rank. -/
theorem kineticEnergy_eq (mix : Mixture g L) (hw : ∀ n z, Multiplier (w n z) (B n) (E n))
    (hsum : ∀ n x, ∑ z, w n z x ^ 2 = 1) :
    kineticEnergy mix = ∑ z, probability mix hw z * measuredKinetic mix hw z - measurementCost mix w := by
  simp only [probability_mul_measured]
  rw [kineticEnergy, measurementCost, ← Finset.mul_sum, Finset.sum_comm, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [← Finset.mul_sum, sum_kinetic_eq_cost (hw k) (hsum k)]
  ring

end QuantumVDW.Localization
