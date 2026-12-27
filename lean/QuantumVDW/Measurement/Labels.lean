module

public import QuantumVDW.Measurement.Core

/-!
# The labels of Section 3 and Lemma 3.2

Version 0.10 (20261226). The label `1` ("thin") of the paper is `0 : Fin 3`, the label `2`
("dense") is `1 : Fin 3`, and the label `3` ("none of them") is `2 : Fin 3`.
-/

@[expose] public section

open Finset
open scoped ContDiff

namespace QuantumVDW.Measurement

/-! ## Functions with a bounded derivative -/

/-- A `C^1` function that is constant to the left of `a` and to the right of `b` has a bounded
derivative. -/
theorem exists_deriv_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {a b c c' : ℝ}
    (hl : ∀ s ≤ a, f s = c) (hr : ∀ s, b ≤ s → f s = c') :
    ∃ K, 0 ≤ K ∧ ∀ s, |deriv f s| ≤ K := by
  have hcont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun s => ?_⟩
  rcases lt_or_ge s a with h | h
  · have he : f =ᶠ[nhds s] fun _ => c := by
      filter_upwards [Iio_mem_nhds h] with r hr' using hl r (le_of_lt hr')
    rw [he.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _
  rcases lt_or_ge b s with h' | h'
  · have he : f =ᶠ[nhds s] fun _ => c' := by
      filter_upwards [Ioi_mem_nhds h'] with r hr' using hr r (le_of_lt hr')
    rw [he.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _
  · exact (Real.norm_eq_abs _ ▸ hK s ⟨h, h'⟩).trans (le_max_left _ _)

/-! ## Gibbs weights on a finite set -/

section Softmax

variable {G : Type*} [Fintype G]

/-- `e^{h_g} / ∑ e^{h_{g'}}`. -/
noncomputable def softmax (h : G → ℝ) (g : G) : ℝ := Real.exp (h g) / ∑ g', Real.exp (h g')

theorem sum_exp_pos [Nonempty G] (h : G → ℝ) : 0 < ∑ g, Real.exp (h g) :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem softmax_pos [Nonempty G] (h : G → ℝ) (g : G) : 0 < softmax h g :=
  div_pos (Real.exp_pos _) (sum_exp_pos h)

theorem sum_softmax [Nonempty G] (h : G → ℝ) : ∑ g, softmax h g = 1 := by
  unfold softmax
  rw [← sum_div, div_self (sum_exp_pos h).ne']

/-- The algebra of the derivative of `A / (A + D)`. -/
theorem abs_quotient_deriv_le {A D A' D' H : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hAD : 0 < A + D)
    (hH : 0 ≤ H) (hA' : |A'| ≤ H * A) (hD' : |D'| ≤ H * D) :
    |(A' * (A + D) - A * (A' + D')) / (A + D) ^ 2|
      ≤ 2 * H * min (A / (A + D)) (1 - A / (A + D)) := by
  have h1 : 1 - A / (A + D) = D / (A + D) := by field_simp; ring
  have hnum : |A' * (A + D) - A * (A' + D')| ≤ 2 * H * (A * D) := by
    have e : A' * (A + D) - A * (A' + D') = A' * D - A * D' := by ring
    rw [e]
    calc |A' * D - A * D'| ≤ |A' * D| + |A * D'| := abs_sub _ _
      _ = |A'| * D + A * |D'| := by rw [abs_mul, abs_mul, abs_of_nonneg hD, abs_of_nonneg hA]
      _ ≤ H * A * D + A * (H * D) := add_le_add (mul_le_mul_of_nonneg_right hA' hD)
          (mul_le_mul_of_nonneg_left hD' hA)
      _ = 2 * H * (A * D) := by ring
  have hx0 : 0 ≤ A / (A + D) := by positivity
  have hy0 : 0 ≤ D / (A + D) := by positivity
  have hx1 : A / (A + D) ≤ 1 := (div_le_one hAD).2 (by linarith)
  have hy1 : D / (A + D) ≤ 1 := (div_le_one hAD).2 (by linarith)
  have hmain : |(A' * (A + D) - A * (A' + D')) / (A + D) ^ 2|
      ≤ 2 * H * (A / (A + D) * (D / (A + D))) := by
    rw [abs_div, abs_of_pos (pow_pos hAD 2), div_le_iff₀ (pow_pos hAD 2)]
    refine hnum.trans (le_of_eq ?_)
    field_simp
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [h1]
  exact le_min (mul_le_of_le_one_right hx0 hy1) (mul_le_of_le_one_left hy0 hx1)

/-- The derivative estimate of Lemma 3.2 (b) for arbitrary Gibbs weights with `|h_g'| ≤ H`. -/
theorem softmax_derivBound [Nonempty G] {h : G → ℝ → ℝ} {h' : G → ℝ} {H x : ℝ}
    (hd : ∀ g, HasDerivAt (h g) (h' g) x) (hH : ∀ g, |h' g| ≤ H) :
    DerivBound (fun g m => softmax (fun g' => h g' m) g) (2 * H) x := by
  classical
  intro S
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH (Classical.arbitrary G))
  have hfun : ∀ m, ∑ g ∈ S, softmax (fun g' => h g' m) g
      = (∑ g ∈ S, Real.exp (h g m))
        / (∑ g ∈ S, Real.exp (h g m) + ∑ g ∈ Sᶜ, Real.exp (h g m)) := by
    intro m
    unfold softmax
    rw [← sum_div, sum_add_sum_compl]
  have hder : ∀ S' : Finset G, HasDerivAt (fun m => ∑ g ∈ S', Real.exp (h g m))
      (∑ g ∈ S', Real.exp (h g x) * h' g) x := fun S' =>
    HasDerivAt.fun_sum fun g _ => (hd g).exp
  have hbd : ∀ S' : Finset G, |∑ g ∈ S', Real.exp (h g x) * h' g|
      ≤ H * ∑ g ∈ S', Real.exp (h g x) := by
    intro S'
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g _ => ?_)
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hH g) (Real.exp_pos _).le
  have hpos : 0 < ∑ g ∈ S, Real.exp (h g x) + ∑ g ∈ Sᶜ, Real.exp (h g x) := by
    rw [sum_add_sum_compl]; exact sum_exp_pos _
  have hq := (hder S).fun_div ((hder S).fun_add (hder Sᶜ)) hpos.ne'
  simp only [hfun]
  rw [hq.deriv]
  exact abs_quotient_deriv_le (sum_nonneg fun g _ => (Real.exp_pos _).le)
    (sum_nonneg fun g _ => (Real.exp_pos _).le) hpos hH0 (hbd S) (hbd Sᶜ)

theorem contDiff_softmax [Nonempty G] {n : WithTop ℕ∞} {h : G → ℝ → ℝ}
    (hh : ∀ g, ContDiff ℝ n (h g)) (g : G) :
    ContDiff ℝ n (fun m => softmax (fun g' => h g' m) g) := by
  unfold softmax
  exact (hh g).exp.div (ContDiff.sum fun g' _ => (hh g').exp) fun m => (sum_exp_pos _).ne'

end Softmax

/-! ## The three labels -/

/-- The function `ψ` of the paper. -/
structure IsCutoff (ψ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  mono : Monotone ψ
  zero : ∀ s ≤ 1, ψ s = 0
  one : ∀ s, 2 ≤ s → ψ s = 1

theorem isCutoff_smoothTransition : IsCutoff fun s => Real.smoothTransition (s - 1) where
  smooth := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  mono := fun _ _ hab => Real.smoothTransition.monotone (sub_le_sub_right hab 1)
  zero := fun _ hs => Real.smoothTransition.zero_of_nonpos (by linarith)
  one := fun _ hs => Real.smoothTransition.one_of_one_le (by linarith)

namespace IsCutoff

variable {ψ : ℝ → ℝ} (hψ : IsCutoff ψ)
include hψ

theorem nonneg (s : ℝ) : 0 ≤ ψ s :=
  (hψ.zero (min s 1) (min_le_right _ _)).symm.le.trans (hψ.mono (min_le_left _ _))

theorem le_one (s : ℝ) : ψ s ≤ 1 :=
  (hψ.mono (le_max_left s 2)).trans (hψ.one (max s 2) (le_max_right _ _)).le

theorem exists_bound : ∃ K, 0 ≤ K ∧ ∀ s, |deriv ψ s| ≤ K :=
  exists_deriv_bound (hψ.smooth.of_le (by norm_num)) hψ.zero hψ.one

end IsCutoff

/-- `u_i(m) = ψ(|m - ρ_i| / ζ)`. -/
noncomputable def awayFrom (ψ : ℝ → ℝ) (ζ ρ m : ℝ) : ℝ := ψ (|m - ρ| / ζ)

section AwayFrom

variable {ψ : ℝ → ℝ} (hψ : IsCutoff ψ) {ζ : ℝ} (hζ : 0 < ζ) (ρ : ℝ)
include hψ hζ

/-- The absolute value does no harm, since `ψ` vanishes near `0`. -/
theorem awayFrom_eq (m : ℝ) :
    awayFrom ψ ζ ρ m = ψ ((m - ρ) / ζ) + ψ (-((m - ρ) / ζ)) := by
  unfold awayFrom
  rcases le_total 0 (m - ρ) with h | h
  · have h0 : 0 ≤ (m - ρ) / ζ := div_nonneg h hζ.le
    rw [abs_of_nonneg h, hψ.zero (-((m - ρ) / ζ)) (by linarith), add_zero]
  · have h0 : (m - ρ) / ζ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hζ.le
    rw [abs_of_nonpos h, hψ.zero ((m - ρ) / ζ) (by linarith), zero_add, neg_div]

theorem contDiff_awayFrom : ContDiff ℝ ∞ (awayFrom ψ ζ ρ) := by
  have h1 : ContDiff ℝ ∞ fun m : ℝ => (m - ρ) / ζ := (contDiff_id.sub contDiff_const).div_const ζ
  rw [funext (awayFrom_eq hψ hζ ρ)]
  exact (hψ.smooth.comp h1).add (hψ.smooth.comp h1.neg)

theorem abs_deriv_awayFrom_le {K : ℝ} (hK : ∀ s, |deriv ψ s| ≤ K) (m : ℝ) :
    |deriv (awayFrom ψ ζ ρ) m| ≤ 2 * K / ζ := by
  have hψd : ∀ s, HasDerivAt ψ (deriv ψ s) s := fun s =>
    (hψ.smooth.differentiable (by norm_num) s).hasDerivAt
  have h1 : HasDerivAt (fun m : ℝ => (m - ρ) / ζ) (1 / ζ) m :=
    ((hasDerivAt_id m).sub_const ρ).div_const ζ
  have h2 := ((hψd ((m - ρ) / ζ)).comp m h1).fun_add
    ((hψd (-((m - ρ) / ζ))).comp m h1.fun_neg)
  have h3 : HasDerivAt (awayFrom ψ ζ ρ) _ m :=
    h2.congr_of_eventuallyEq (Filter.Eventually.of_forall (awayFrom_eq hψ hζ ρ))
  rw [h3.deriv]
  have e : deriv ψ ((m - ρ) / ζ) * (1 / ζ) + deriv ψ (-((m - ρ) / ζ)) * -(1 / ζ)
      = (deriv ψ ((m - ρ) / ζ) - deriv ψ (-((m - ρ) / ζ))) / ζ := by ring
  rw [e, abs_div, abs_of_pos hζ]
  refine div_le_div_of_nonneg_right ?_ hζ.le
  have := abs_sub (deriv ψ ((m - ρ) / ζ)) (deriv ψ (-((m - ρ) / ζ)))
  linarith [hK ((m - ρ) / ζ), hK (-((m - ρ) / ζ))]

theorem awayFrom_eq_one {m : ℝ} (h : 2 * ζ ≤ |m - ρ|) : awayFrom ψ ζ ρ m = 1 :=
  hψ.one _ ((le_div_iff₀ hζ).2 h)

theorem awayFrom_eq_zero {m : ℝ} (h : |m - ρ| ≤ ζ) : awayFrom ψ ζ ρ m = 0 :=
  hψ.zero _ ((div_le_one hζ).2 h)

end AwayFrom

/-- `h_1 = -B u_1`, `h_2 = -B u_2`, `h_3 = -B (1 - u_1 u_2)`. -/
noncomputable def labelExponent (ψ : ℝ → ℝ) (B ζ ρ₁ ρ₂ : ℝ) : Fin 3 → ℝ → ℝ :=
  ![fun m => -B * awayFrom ψ ζ ρ₁ m, fun m => -B * awayFrom ψ ζ ρ₂ m,
    fun m => -B * (1 - awayFrom ψ ζ ρ₁ m * awayFrom ψ ζ ρ₂ m)]

/-- The probabilities `π_g(m)` of Section 3. -/
noncomputable def labelProb (ψ : ℝ → ℝ) (B ζ ρ₁ ρ₂ : ℝ) (g : Fin 3) (m : ℝ) : ℝ :=
  softmax (fun g' => labelExponent ψ B ζ ρ₁ ρ₂ g' m) g

/-- The label `g` is false for the averaged density `m`. -/
def IsFalseLabel (ζ ρ₁ ρ₂ m : ℝ) (g : Fin 3) : Prop :=
  (g = 0 ∧ 2 * ζ < |m - ρ₁|) ∨ (g = 1 ∧ 2 * ζ < |m - ρ₂|) ∨
    (g = 2 ∧ (|m - ρ₁| < ζ ∨ |m - ρ₂| < ζ))

theorem labelProb_pos (ψ : ℝ → ℝ) (B ζ ρ₁ ρ₂ : ℝ) (g : Fin 3) (m : ℝ) :
    0 < labelProb ψ B ζ ρ₁ ρ₂ g m := softmax_pos _ g

theorem sum_labelProb (ψ : ℝ → ℝ) (B ζ ρ₁ ρ₂ m : ℝ) :
    ∑ g, labelProb ψ B ζ ρ₁ ρ₂ g m = 1 := sum_softmax _

section Lemma32

variable {ψ : ℝ → ℝ} (hψ : IsCutoff ψ) {B ζ : ℝ} (hζ : 0 < ζ) (ρ₁ ρ₂ : ℝ)

include hψ hζ in
theorem contDiff_labelExponent (g : Fin 3) : ContDiff ℝ ∞ (labelExponent ψ B ζ ρ₁ ρ₂ g) := by
  have h1 := contDiff_awayFrom hψ hζ ρ₁
  have h2 := contDiff_awayFrom hψ hζ ρ₂
  fin_cases g
  · exact contDiff_const.mul h1
  · exact contDiff_const.mul h2
  · exact contDiff_const.mul (contDiff_const.sub (h1.mul h2))

include hψ hζ in
theorem contDiff_labelProb (g : Fin 3) : ContDiff ℝ ∞ (labelProb ψ B ζ ρ₁ ρ₂ g) :=
  contDiff_softmax (contDiff_labelExponent hψ hζ ρ₁ ρ₂) g

include hψ hζ in
theorem abs_deriv_labelExponent_le (hB : 0 ≤ B) {K : ℝ} (hK : ∀ s, |deriv ψ s| ≤ K)
    (g : Fin 3) (m : ℝ) : |deriv (labelExponent ψ B ζ ρ₁ ρ₂ g) m| ≤ 4 * K / ζ * B := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have d : ∀ ρ, HasDerivAt (awayFrom ψ ζ ρ) (deriv (awayFrom ψ ζ ρ) m) m := fun ρ =>
    ((contDiff_awayFrom hψ hζ ρ).differentiable (by norm_num) m).hasDerivAt
  have b : ∀ ρ, |deriv (awayFrom ψ ζ ρ) m| ≤ 2 * K / ζ := fun ρ =>
    abs_deriv_awayFrom_le hψ hζ ρ hK m
  have hQ : 0 ≤ 2 * K / ζ := by positivity
  have e4 : 4 * K / ζ * B = 2 * (B * (2 * K / ζ)) := by ring
  have hBQ : 0 ≤ B * (2 * K / ζ) := mul_nonneg hB hQ
  have single : ∀ ρ, |deriv (fun m => -B * awayFrom ψ ζ ρ m) m| ≤ 4 * K / ζ * B := by
    intro ρ
    rw [((d ρ).const_mul (-B)).deriv, abs_mul, abs_neg, abs_of_nonneg hB, e4]
    linarith [mul_le_mul_of_nonneg_left (b ρ) hB]
  fin_cases g
  · exact single ρ₁
  · exact single ρ₂
  · have h := (((d ρ₁).fun_mul (d ρ₂)).const_sub 1).const_mul (-B)
    change |deriv (fun m => -B * (1 - awayFrom ψ ζ ρ₁ m * awayFrom ψ ζ ρ₂ m)) m| ≤ _
    rw [h.deriv, abs_mul, abs_neg, abs_of_nonneg hB, abs_neg, e4]
    have u : ∀ ρ, |awayFrom ψ ζ ρ m| ≤ 1 := fun ρ => by
      unfold awayFrom
      rw [abs_of_nonneg (hψ.nonneg _)]; exact hψ.le_one _
    have t1 : |deriv (awayFrom ψ ζ ρ₁) m * awayFrom ψ ζ ρ₂ m| ≤ 2 * K / ζ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (u ρ₂)).trans (b ρ₁)
    have t2 : |awayFrom ψ ζ ρ₁ m * deriv (awayFrom ψ ζ ρ₂) m| ≤ 2 * K / ζ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (u ρ₁)).trans (b ρ₂)
    have t3 := (abs_add_le (deriv (awayFrom ψ ζ ρ₁) m * awayFrom ψ ζ ρ₂ m)
      (awayFrom ψ ζ ρ₁ m * deriv (awayFrom ψ ζ ρ₂) m)).trans (add_le_add t1 t2)
    calc B * _ ≤ B * (2 * K / ζ + 2 * K / ζ) := mul_le_mul_of_nonneg_left t3 hB
      _ = 2 * (B * (2 * K / ζ)) := by ring

include hψ hζ in
/-- **Lemma 3.2 (b)** with an explicit constant: `K` is a bound for `|ψ'|`. -/
theorem labelProb_derivBound (hB : 0 ≤ B) {K : ℝ} (hK : ∀ s, |deriv ψ s| ≤ K) (m : ℝ) :
    DerivBound (labelProb ψ B ζ ρ₁ ρ₂) (8 * K / ζ * B) m := by
  have h := softmax_derivBound (h := labelExponent ψ B ζ ρ₁ ρ₂)
    (fun g => ((contDiff_labelExponent (B := B) hψ hζ ρ₁ ρ₂ g).differentiable
      (by norm_num) m).hasDerivAt)
    (fun g => abs_deriv_labelExponent_le hψ hζ ρ₁ ρ₂ hB hK g m)
  have e : 2 * (4 * K / ζ * B) = 8 * K / ζ * B := by ring
  rw [e] at h
  exact h

/-- The finite estimate behind Lemma 3.2 (a). -/
theorem false_weight_le {B a b : ℝ} (hB : 0 ≤ B) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hab : a = 1 ∨ b = 1) (F₁ F₂ F₃ : Prop) [Decidable F₁] [Decidable F₂]
    [Decidable F₃] (h1 : F₁ → a = 1) (h2 : F₂ → b = 1) (h3 : F₃ → a = 0 ∨ b = 0) :
    (if F₁ then Real.exp (-B * a) else 0) + (if F₂ then Real.exp (-B * b) else 0)
        + (if F₃ then Real.exp (-B * (1 - a * b)) else 0)
      ≤ Real.exp (-B / 2) * (Real.exp (-B * a) + Real.exp (-B * b)
        + Real.exp (-B * (1 - a * b))) := by
  set y := Real.exp (-B / 2) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hsq : Real.exp (-B * 1) = y ^ 2 := by
    rw [hy, sq, ← Real.exp_add]; congr 1; ring
  have p1 := Real.exp_pos (-B * a)
  have p2 := Real.exp_pos (-B * b)
  have p3 := Real.exp_pos (-B * (1 - a * b))
  -- one of the three weights is at least `y`
  have hbig : y ≤ Real.exp (-B * a) + Real.exp (-B * b) + Real.exp (-B * (1 - a * b)) := by
    have key : ∀ s, s ≤ 1 / 2 → y ≤ Real.exp (-B * s) := fun s hs => by
      rw [hy]; exact Real.exp_le_exp.2 (by nlinarith)
    rcases le_total a (1 / 2) with h | h
    · linarith [key a h]
    rcases le_total b (1 / 2) with h' | h'
    · linarith [key b h']
    · have : 1 - a * b ≤ 1 / 2 := by rcases hab with e | e <;> rw [e] <;> linarith
      linarith [key _ this]
  have hone : y ^ 2 ≤ y * (Real.exp (-B * a) + Real.exp (-B * b)
      + Real.exp (-B * (1 - a * b))) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hbig hy0.le
  -- two false labels: the third weight is `1`
  have htwo : y ^ 2 + y ^ 2 ≤ y * (y ^ 2 + y ^ 2 + 1) := by
    nlinarith [mul_nonneg hy0.le (sq_nonneg (2 * y - 1))]
  have e0 : Real.exp (-B * 0) = 1 := by simp
  by_cases f1 : F₁ <;> by_cases f2 : F₂ <;> by_cases f3 : F₃ <;>
    simp only [f1, f2, f3, ite_true, ite_false, add_zero, zero_add]
  · have ea := h1 f1; have eb := h2 f2
    rcases h3 f3 with e | e <;> linarith
  · have ea := h1 f1; have eb := h2 f2
    have e : 1 - a * b = 0 := by rw [ea, eb]; norm_num
    rw [e, ea, eb, hsq, e0]; exact htwo
  · have ea := h1 f1
    have eb : b = 0 := by rcases h3 f3 with e | e <;> linarith
    have e : 1 - a * b = 1 := by rw [eb]; ring
    rw [e, ea, eb, hsq, e0]; linarith [htwo]
  · rw [h1 f1] at hone ⊢; rw [hsq] at hone ⊢; exact hone
  · have eb := h2 f2
    have ea : a = 0 := by rcases h3 f3 with e | e <;> linarith
    have e : 1 - a * b = 1 := by rw [ea]; ring
    rw [e, ea, eb, hsq, e0]; linarith [htwo]
  · rw [h2 f2] at hone ⊢; rw [hsq] at hone ⊢; exact hone
  · have e : 1 - a * b = 1 := by rcases h3 f3 with e | e <;> rw [e] <;> ring
    rw [e] at hone ⊢; rw [hsq] at hone ⊢; exact hone
  · positivity

include hψ hζ in
open Classical in
/-- **Lemma 3.2 (a).** In the paper `ζ = (ρ₂ - ρ₁) / 16`; only `4 ζ ≤ |ρ₁ - ρ₂|` is used. -/
theorem false_label_prob_le (hB : 0 ≤ B) (hρ : 4 * ζ ≤ |ρ₁ - ρ₂|) (m : ℝ) :
    ∑ g with IsFalseLabel ζ ρ₁ ρ₂ m g, labelProb ψ B ζ ρ₁ ρ₂ g m ≤ Real.exp (-B / 2) := by
  have hfar : 2 * ζ ≤ |m - ρ₁| ∨ 2 * ζ ≤ |m - ρ₂| := by
    by_contra hcon
    push Not at hcon
    have := abs_sub_le ρ₁ m ρ₂
    rw [abs_sub_comm ρ₁ m] at this
    linarith [hcon.1, hcon.2]
  have key := false_weight_le (B := B) (a := awayFrom ψ ζ ρ₁ m) (b := awayFrom ψ ζ ρ₂ m) hB
    (hψ.nonneg _) (hψ.nonneg _)
    (hfar.imp (awayFrom_eq_one hψ hζ ρ₁) (awayFrom_eq_one hψ hζ ρ₂))
    (2 * ζ < |m - ρ₁|) (2 * ζ < |m - ρ₂|) (|m - ρ₁| < ζ ∨ |m - ρ₂| < ζ)
    (fun h => awayFrom_eq_one hψ hζ ρ₁ h.le) (fun h => awayFrom_eq_one hψ hζ ρ₂ h.le)
    (Or.imp (fun h => awayFrom_eq_zero hψ hζ ρ₁ h.le) fun h => awayFrom_eq_zero hψ hζ ρ₂ h.le)
  have hZ := sum_exp_pos fun g => labelExponent ψ B ζ ρ₁ ρ₂ g m
  unfold labelProb softmax
  rw [← sum_div, div_le_iff₀ hZ, sum_filter, Fin.sum_univ_three, Fin.sum_univ_three]
  simpa [IsFalseLabel, labelExponent] using key

include hψ hζ in
open Classical in
/-- **Lemma 3.2.** The constant `C` does not depend on `B`. -/
theorem lemma_3_2 (hρ : 4 * ζ ≤ |ρ₁ - ρ₂|) :
    ∃ C, 0 ≤ C ∧ ∀ B, 0 ≤ B →
      (∀ m, ∑ g with IsFalseLabel ζ ρ₁ ρ₂ m g, labelProb ψ B ζ ρ₁ ρ₂ g m ≤ Real.exp (-B / 2)) ∧
      (∀ g m, 0 < labelProb ψ B ζ ρ₁ ρ₂ g m) ∧
      ∀ m, DerivBound (labelProb ψ B ζ ρ₁ ρ₂) (C * B) m := by
  obtain ⟨K, hK0, hK⟩ := hψ.exists_bound
  exact ⟨8 * K / ζ, by positivity, fun B hB => ⟨false_label_prob_le hψ hζ ρ₁ ρ₂ hB hρ,
    labelProb_pos ψ B ζ ρ₁ ρ₂, labelProb_derivBound hψ hζ ρ₁ ρ₂ hB hK⟩⟩

end Lemma32

end QuantumVDW.Measurement
