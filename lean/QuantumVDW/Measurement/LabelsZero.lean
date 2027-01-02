module

public import QuantumVDW.Measurement.Labels

/-!
# The labels of Section 7 and Lemma 7.1

Version 0.10 (20261226). The labels are `0, 1 : Fin 2` as in the paper. The function `h` of the
paper is `B * η` with a fixed smooth function `η`.
-/

@[expose] public section

open Finset
open scoped ContDiff

namespace QuantumVDW.Measurement

/-- The fixed functions `χ₀` and `η = h / B` of Section 7. In the paper `ξ ≤ ζ / 4` and
`ζ = ρ₂ / 16`, so `4 ξ < ρ₂ - 2 ζ`. -/
structure IsLabelProfile (χ η : ℝ → ℝ) (ξ ζ ρ : ℝ) : Prop where
  ξ_pos : 0 < ξ
  ζ_pos : 0 < ζ
  gap : 4 * ξ < ρ - 2 * ζ
  χ_smooth : ContDiff ℝ ∞ χ
  χ_mono : Monotone χ
  χ_zero : ∀ m ≤ 3 * ξ, χ m = 0
  χ_pos : ∀ m, 3 * ξ < m → 0 < χ m
  χ_one : ∀ m, 4 * ξ ≤ m → χ m = 1
  η_smooth : ContDiff ℝ ∞ η
  η_left : ∀ m ≤ ρ - 2 * ζ, η m = 1
  η_right : ∀ m, ρ - ζ ≤ m → η m = -1

/-- Functions as in the paper exist. -/
theorem exists_labelProfile {ξ ζ ρ : ℝ} (hξ : 0 < ξ) (hζ : 0 < ζ) (hgap : 4 * ξ < ρ - 2 * ζ) :
    IsLabelProfile (fun m => Real.smoothTransition ((m - 3 * ξ) / ξ))
      (fun m => 1 - 2 * Real.smoothTransition ((m - (ρ - 2 * ζ)) / ζ)) ξ ζ ρ where
  ξ_pos := hξ
  ζ_pos := hζ
  gap := hgap
  χ_smooth := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const ξ)
  χ_mono := fun a b hab => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right hab _) hξ.le)
  χ_zero := fun m hm => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hξ.le)
  χ_pos := fun m hm => Real.smoothTransition.pos_of_pos (div_pos (by linarith) hξ)
  χ_one := fun m hm => Real.smoothTransition.one_of_one_le ((le_div_iff₀ hξ).2 (by linarith))
  η_smooth := contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const ζ)))
  η_left := fun m hm => by
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hζ.le)]
    norm_num
  η_right := fun m hm => by
    rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hζ).2 (by linarith))]
    norm_num

/-- `π_1(m) = χ₀(m)^2 / (1 + e^{h(m)})`. -/
noncomputable def denseProb (χ η : ℝ → ℝ) (B m : ℝ) : ℝ := χ m ^ 2 / (1 + Real.exp (B * η m))

/-- The two probabilities `π_0 = 1 - π_1` and `π_1`. -/
noncomputable def labelProb₀ (χ η : ℝ → ℝ) (B : ℝ) : Fin 2 → ℝ → ℝ :=
  ![fun m => 1 - denseProb χ η B m, denseProb χ η B]

@[simp] theorem labelProb₀_zero (χ η : ℝ → ℝ) (B m : ℝ) :
    labelProb₀ χ η B 0 m = 1 - denseProb χ η B m := rfl

@[simp] theorem labelProb₀_one (χ η : ℝ → ℝ) (B m : ℝ) :
    labelProb₀ χ η B 1 m = denseProb χ η B m := rfl

theorem labelProb₀_add (χ η : ℝ → ℝ) (B m : ℝ) :
    labelProb₀ χ η B 0 m + labelProb₀ χ η B 1 m = 1 := by simp

/-- `0` is false if `m ≥ ρ₂ - ζ`, and `1` is false if `m ≤ ρ₂ - 2 ζ`. -/
def IsFalseLabel₀ (ζ ρ m : ℝ) (g : Fin 2) : Prop :=
  (g = 0 ∧ ρ - ζ ≤ m) ∨ (g = 1 ∧ m ≤ ρ - 2 * ζ)

namespace IsLabelProfile

variable {χ η : ℝ → ℝ} {ξ ζ ρ : ℝ} (hp : IsLabelProfile χ η ξ ζ ρ)
include hp

theorem χ_nonneg (m : ℝ) : 0 ≤ χ m := by
  rcases le_or_gt m (3 * ξ) with h | h
  · exact (hp.χ_zero m h).symm.le
  · exact (hp.χ_pos m h).le

theorem χ_le_one (m : ℝ) : χ m ≤ 1 :=
  (hp.χ_mono (le_max_left m (4 * ξ))).trans (hp.χ_one _ (le_max_right _ _)).le

theorem χ_sq_le_one (m : ℝ) : χ m ^ 2 ≤ 1 := pow_le_one₀ (hp.χ_nonneg m) (hp.χ_le_one m)

omit hp in
theorem denom_pos (B m : ℝ) : 0 < 1 + Real.exp (B * η m) := by positivity

omit hp in
theorem denseProb_nonneg (B m : ℝ) : 0 ≤ denseProb χ η B m :=
  div_nonneg (sq_nonneg _) (denom_pos B m).le

/-- `π_0 > 0` everywhere. -/
theorem denseProb_lt_one (B m : ℝ) : denseProb χ η B m < 1 := by
  unfold denseProb
  rw [div_lt_one (denom_pos B m)]
  linarith [hp.χ_sq_le_one m, Real.exp_pos (B * η m)]

theorem labelProb₀_nonneg (B : ℝ) (g : Fin 2) (m : ℝ) : 0 ≤ labelProb₀ χ η B g m := by
  fin_cases g
  · exact sub_nonneg.2 (hp.denseProb_lt_one B m).le
  · exact denseProb_nonneg B m

/-- **Lemma 7.1 (a).** For `m ≤ 3 ξ` the label is `0` with probability `1`. -/
theorem label_certain (B : ℝ) {m : ℝ} (hm : m ≤ 3 * ξ) :
    labelProb₀ χ η B 0 m = 1 ∧ labelProb₀ χ η B 1 m = 0 := by
  simp [denseProb, hp.χ_zero m hm]

/-- **Lemma 7.1 (b), label `0`.** -/
theorem false_zero_le (B : ℝ) {m : ℝ} (hm : ρ - ζ ≤ m) :
    labelProb₀ χ η B 0 m ≤ Real.exp (-B) := by
  have h4 : 4 * ξ ≤ m := by linarith [hp.gap, hp.ζ_pos]
  have hpos := Real.exp_pos (-B)
  rw [labelProb₀_zero, denseProb, hp.χ_one m h4, hp.η_right m hm, mul_neg_one, one_pow,
    one_sub_div (by positivity), div_le_iff₀ (by positivity)]
  nlinarith

/-- **Lemma 7.1 (b), label `1`.** -/
theorem false_one_le (B : ℝ) {m : ℝ} (hm : m ≤ ρ - 2 * ζ) :
    labelProb₀ χ η B 1 m ≤ Real.exp (-B) := by
  have hpos := Real.exp_pos B
  rw [labelProb₀_one, denseProb, hp.η_left m hm, mul_one, div_le_iff₀ (by positivity), mul_add,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  linarith [hp.χ_sq_le_one m, Real.exp_pos (-B)]

open Classical in
/-- **Lemma 7.1 (b).** -/
theorem false_label_le (B m : ℝ) :
    ∑ g with IsFalseLabel₀ ζ ρ m g, labelProb₀ χ η B g m ≤ Real.exp (-B) := by
  have hpos := Real.exp_pos (-B)
  rw [sum_filter, Fin.sum_univ_two]
  by_cases h0 : ρ - ζ ≤ m
  · have h1 : ¬ m ≤ ρ - 2 * ζ := by linarith [hp.ζ_pos]
    simpa [IsFalseLabel₀, h0, h1] using hp.false_zero_le B h0
  · by_cases h1 : m ≤ ρ - 2 * ζ
    · simpa [IsFalseLabel₀, h0, h1] using hp.false_one_le B h1
    · simpa [IsFalseLabel₀, h0, h1] using hpos.le

theorem contDiff_denom (B : ℝ) : ContDiff ℝ ∞ fun m => 1 + Real.exp (B * η m) :=
  contDiff_const.add (contDiff_const.mul hp.η_smooth).exp

theorem contDiff_denseProb (B : ℝ) : ContDiff ℝ ∞ (denseProb χ η B) :=
  (hp.χ_smooth.pow 2).div (hp.contDiff_denom B) fun m => (denom_pos B m).ne'

theorem contDiff_labelProb₀ (B : ℝ) (g : Fin 2) : ContDiff ℝ ∞ (labelProb₀ χ η B g) := by
  fin_cases g
  · exact contDiff_const.sub (hp.contDiff_denseProb B)
  · exact hp.contDiff_denseProb B

/-- **Lemma 7.1 (c), first part.** The square roots of `π_0` and `π_1` are smooth. -/
theorem contDiff_sqrt_labelProb₀ (B : ℝ) (g : Fin 2) :
    ContDiff ℝ ∞ fun m => √(labelProb₀ χ η B g m) := by
  fin_cases g
  · exact (contDiff_const.sub (hp.contDiff_denseProb B)).sqrt fun m =>
      (sub_pos.2 (hp.denseProb_lt_one B m)).ne'
  · have e : ∀ m, √(denseProb χ η B m) = χ m / √(1 + Real.exp (B * η m)) := fun m => by
      unfold denseProb
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hp.χ_nonneg m)]
    change ContDiff ℝ ∞ fun m => √(denseProb χ η B m)
    simp_rw [e]
    exact hp.χ_smooth.div ((hp.contDiff_denom B).sqrt fun m => (denom_pos B m).ne') fun m =>
      (Real.sqrt_pos.2 (denom_pos B m)).ne'

theorem hasDerivAt_denseProb (B m : ℝ) :
    HasDerivAt (denseProb χ η B)
      ((2 * χ m * deriv χ m * (1 + Real.exp (B * η m))
        - χ m ^ 2 * (Real.exp (B * η m) * (B * deriv η m))) / (1 + Real.exp (B * η m)) ^ 2) m := by
  have h1 := (hp.χ_smooth.differentiable (by norm_num) m).hasDerivAt
  have h2 := (hp.η_smooth.differentiable (by norm_num) m).hasDerivAt
  have h3 := (h1.fun_pow 2).fun_div (((h2.const_mul B).exp).const_add 1) (denom_pos B m).ne'
  have e : ((2 : ℕ) : ℝ) * χ m ^ (2 - 1) = 2 * χ m := by norm_num
  rw [e] at h3
  exact h3

theorem deriv_labelProb₀_zero (B m : ℝ) :
    deriv (labelProb₀ χ η B 0) m = -deriv (labelProb₀ χ η B 1) m :=
  ((hp.hasDerivAt_denseProb B m).differentiableAt.hasDerivAt.const_sub 1).deriv

theorem exists_bounds : ∃ K L, 0 ≤ K ∧ 0 ≤ L ∧ (∀ m, |deriv χ m| ≤ K) ∧ ∀ m, |deriv η m| ≤ L := by
  obtain ⟨K, hK0, hK⟩ := exists_deriv_bound (hp.χ_smooth.of_le (by norm_num)) hp.χ_zero hp.χ_one
  obtain ⟨L, hL0, hL⟩ := exists_deriv_bound (hp.η_smooth.of_le (by norm_num)) hp.η_left hp.η_right
  exact ⟨K, L, hK0, hL0, hK, hL⟩

/-- **Lemma 7.1 (c), the two derivative estimates**, with explicit constants. -/
theorem sq_deriv_denseProb_le {B K L : ℝ} (hB : 0 ≤ B) (hK : ∀ m, |deriv χ m| ≤ K)
    (hL : ∀ m, |deriv η m| ≤ L) (m : ℝ) :
    deriv (denseProb χ η B) m ^ 2
        ≤ (4 * K ^ 2 + L ^ 2 * B ^ 2) * (denseProb χ η B m * (1 - denseProb χ η B m)) ∧
      deriv (denseProb χ η B) m ^ 2
        ≤ (4 * K ^ 2 + L ^ 2 * B ^ 2) * (1 - denseProb χ η B m) ^ 2 := by
  have hq0 := denseProb_nonneg (χ := χ) (η := η) B m
  have hq1 := (hp.denseProb_lt_one B m).le
  set q := denseProb χ η B m with hq
  have hr0 : 0 ≤ 1 - q := by linarith
  have hqr : 0 ≤ q * (1 - q) := mul_nonneg hq0 hr0
  have hK2 : deriv χ m ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hK m) 2
  have hL2 : deriv η m ^ 2 ≤ L ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hL m) 2
  have hLB : 0 ≤ L ^ 2 * B ^ 2 := by positivity
  rw [(hp.hasDerivAt_denseProb B m).deriv]
  rcases le_or_gt m (4 * ξ) with h | h
  · -- here `h = B` is constant
    have hηe : η =ᶠ[nhds m] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds (lt_of_le_of_lt h hp.gap)] with r hr using hp.η_left r hr.le
    have hη0 : deriv η m = 0 := by rw [hηe.deriv_eq, deriv_const]
    have hη1 : η m = 1 := hηe.self_of_nhds
    have hE : 2 ≤ 1 + Real.exp (B * η m) := by
      rw [hη1, mul_one]; linarith [Real.one_le_exp hB]
    have hqE : q * (1 + Real.exp (B * η m)) = χ m ^ 2 := div_mul_cancel₀ _ (denom_pos B m).ne'
    set E := 1 + Real.exp (B * η m) with hEdef
    have hEpos : 0 < E := by linarith
    have hqhalf : q ≤ 1 / 2 := by nlinarith [hp.χ_sq_le_one m]
    have hval : ((2 * χ m * deriv χ m * E - χ m ^ 2 * (Real.exp (B * η m) * (B * deriv η m)))
        / E ^ 2) ^ 2 = 4 * deriv χ m ^ 2 * (q / E) := by
      rw [hη0]
      have hqe : q = χ m ^ 2 / E := rfl
      rw [hqe]
      field_simp
      ring
    have hqE2 : q / E ≤ q / 2 := div_le_div_of_nonneg_left hq0 (by norm_num) hE
    have hstep : 4 * deriv χ m ^ 2 * (q / E) ≤ 4 * K ^ 2 * (q / 2) :=
      mul_le_mul (by linarith) hqE2 (by positivity) (by positivity)
    rw [hval]
    constructor
    · refine hstep.trans ?_
      nlinarith [mul_nonneg (sq_nonneg K) (mul_nonneg hq0 (by linarith : (0:ℝ) ≤ 1 / 2 - q)),
        mul_nonneg hLB hqr]
    · refine hstep.trans ?_
      nlinarith [mul_nonneg (sq_nonneg K) (by nlinarith : (0:ℝ) ≤ (1 - q) ^ 2 - q / 2),
        mul_nonneg hLB (sq_nonneg (1 - q))]
  · -- here `χ = 1`
    have hχe : χ =ᶠ[nhds m] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h] with r hr using hp.χ_one r (le_of_lt hr)
    have hχ0 : deriv χ m = 0 := by rw [hχe.deriv_eq, deriv_const]
    have hχ1 : χ m = 1 := hχe.self_of_nhds
    have hval : ((2 * χ m * deriv χ m * (1 + Real.exp (B * η m))
        - χ m ^ 2 * (Real.exp (B * η m) * (B * deriv η m))) / (1 + Real.exp (B * η m)) ^ 2) ^ 2
        = deriv η m ^ 2 * B ^ 2 * (q ^ 2 * (1 - q) ^ 2) := by
      have hqe : q = 1 / (1 + Real.exp (B * η m)) := by rw [hq, denseProb, hχ1, one_pow]
      have hne := (denom_pos (η := η) B m).ne'
      rw [hχ0, hχ1, hqe]
      field_simp
      ring
    rw [hval]
    have hstep : deriv η m ^ 2 * B ^ 2 ≤ 4 * K ^ 2 + L ^ 2 * B ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hL2 (sq_nonneg B), sq_nonneg K]
    constructor
    · refine mul_le_mul hstep ?_ (by positivity) (by positivity)
      nlinarith [mul_nonneg hqr (by nlinarith : (0:ℝ) ≤ 1 - q * (1 - q))]
    · refine mul_le_mul hstep ?_ (by positivity) (by positivity)
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hq0 hq1)

/-- **Lemma 7.1 (c), second part.** The constant `C` does not depend on `B ≥ 1`. -/
theorem exists_sq_deriv_le :
    ∃ C, 0 ≤ C ∧ ∀ B, 1 ≤ B → ∀ m,
      deriv (labelProb₀ χ η B 1) m ^ 2
          ≤ C * B ^ 2 * (labelProb₀ χ η B 1 m * labelProb₀ χ η B 0 m) ∧
        deriv (labelProb₀ χ η B 0) m ^ 2 ≤ C * B ^ 2 * labelProb₀ χ η B 0 m ^ 2 := by
  obtain ⟨K, L, hK0, hL0, hK, hL⟩ := hp.exists_bounds
  refine ⟨4 * K ^ 2 + L ^ 2, by positivity, fun B hB m => ?_⟩
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  have hc : 4 * K ^ 2 + L ^ 2 * B ^ 2 ≤ (4 * K ^ 2 + L ^ 2) * B ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg K) (sub_nonneg.2 hB2)]
  obtain ⟨h1, h0⟩ := hp.sq_deriv_denseProb_le (by linarith : (0:ℝ) ≤ B) hK hL m
  rw [hp.deriv_labelProb₀_zero B m, neg_sq]
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hc (mul_nonneg (hp.labelProb₀_nonneg B 1 m)
      (hp.labelProb₀_nonneg B 0 m))),
    h0.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))⟩

/-- For `m ≤ 3 ξ` both derivatives are zero (used in Lemma 7.10). -/
theorem deriv_eq_zero (B : ℝ) {m : ℝ} (hm : m ≤ 3 * ξ) (g : Fin 2) :
    deriv (labelProb₀ χ η B g) m = 0 := by
  have h1 : deriv (labelProb₀ χ η B 1) m = 0 := by
    change deriv (denseProb χ η B) m = 0
    rw [(hp.hasDerivAt_denseProb B m).deriv, hp.χ_zero m hm]
    simp
  fin_cases g
  · exact (hp.deriv_labelProb₀_zero B m).trans (by rw [h1, neg_zero])
  · exact h1

open Classical in
/-- **Lemma 7.1.** -/
theorem lemma_7_1 :
    (∀ B m, m ≤ 3 * ξ → labelProb₀ χ η B 0 m = 1) ∧
    (∀ B m, ∑ g with IsFalseLabel₀ ζ ρ m g, labelProb₀ χ η B g m ≤ Real.exp (-B)) ∧
    (∀ B g, ContDiff ℝ ∞ fun m => √(labelProb₀ χ η B g m)) ∧
    ∃ C, 0 ≤ C ∧ ∀ B, 1 ≤ B → ∀ m,
      deriv (labelProb₀ χ η B 1) m ^ 2
          ≤ C * B ^ 2 * (labelProb₀ χ η B 1 m * labelProb₀ χ η B 0 m) ∧
        deriv (labelProb₀ χ η B 0) m ^ 2 ≤ C * B ^ 2 * labelProb₀ χ η B 0 m ^ 2 :=
  ⟨fun B _ hm => (hp.label_certain B hm).1, hp.false_label_le, hp.contDiff_sqrt_labelProb₀,
    hp.exists_sq_deriv_le⟩

end IsLabelProfile

end QuantumVDW.Measurement
