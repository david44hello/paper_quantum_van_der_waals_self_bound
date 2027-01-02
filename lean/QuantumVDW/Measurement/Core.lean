module

public import Mathlib

/-!
# The finite calculus inequality for the cost of a measurement

Version 0.10 (20261226), for "Quantum van der Waals", Proposition 4.2 (c) and Lemma 7.10.

* `T` : the values `g'` of the labels of all other blocks, with weights `w t`,
* `G` : the values of the label of the singled-out block, with probabilities `p g`,
* `Z` : the outcomes (partitions `Π`), and `f t g` is the outcome of the family `(t, g)`,
* `V t g` : the event that a visible wall is near the singled-out block.

A quotient `y ^ 2 / 0` is `0` in Lean. In all statements the numerator is `0` as well when the
denominator is `0` (`deriv_outcomeMass_eq_zero`), so this is the convention of the paper.
-/

@[expose] public section

open Finset

namespace QuantumVDW.Measurement

/-- Weighted convexity of `y ^ 2 / z` on `{z > 0} ∪ {y = z = 0}`. -/
theorem sq_sum_div_le {ι : Type*} (s : Finset ι) (w y q : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hq : ∀ i ∈ s, 0 ≤ q i) (hy : ∀ i ∈ s, q i = 0 → y i = 0) :
    (∑ i ∈ s, w i * y i) ^ 2 / (∑ i ∈ s, w i * q i) ≤ ∑ i ∈ s, w i * (y i ^ 2 / q i) := by
  have hA : 0 ≤ ∑ i ∈ s, w i * q i := sum_nonneg fun i hi => mul_nonneg (hw i hi) (hq i hi)
  have hB' : ∀ i ∈ s, 0 ≤ w i * (y i ^ 2 / q i) := fun i hi =>
    mul_nonneg (hw i hi) (div_nonneg (sq_nonneg _) (hq i hi))
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := fun i => w i * y i)
    (f := fun i => w i * q i) (g := fun i => w i * (y i ^ 2 / q i))
    (fun i hi => mul_nonneg (hw i hi) (hq i hi)) hB' (by
      intro i hi
      by_cases h0 : q i = 0
      · simp [h0, hy i hi h0]
      · refine le_of_eq ?_
        field_simp)
  refine div_le_of_le_mul₀ hA (sum_nonneg hB') ?_
  rw [mul_comm]
  exact hcs

section Fiber

variable {T G Z : Type*} [Fintype T] [Fintype G] [DecidableEq Z]

/-- `π_G` for the set `G = {g | f g = z}` of the labels that give the outcome `z`. -/
def fiberSum (f : G → Z) (p : G → ℝ) (z : Z) : ℝ := ∑ g with f g = z, p g

/-- The averaged probability of the outcome `z`, `∑ t, w t * π_{G(t,z)}`. -/
def outcomeMass (w : T → ℝ) (f : T → G → Z) (p : G → ℝ) (z : Z) : ℝ :=
  ∑ t, w t * fiberSum (f t) p z

theorem fiberSum_nonneg {p : G → ℝ} (hp : ∀ g, 0 ≤ p g) (f : G → Z) (z : Z) :
    0 ≤ fiberSum f p z := sum_nonneg fun g _ => hp g

theorem outcomeMass_nonneg {w : T → ℝ} (hw : ∀ t, 0 ≤ w t) {p : G → ℝ} (hp : ∀ g, 0 ≤ p g)
    (f : T → G → Z) (z : Z) : 0 ≤ outcomeMass w f p z :=
  sum_nonneg fun t _ => mul_nonneg (hw t) (fiberSum_nonneg hp (f t) z)

theorem sum_fiberSum [Fintype Z] (f : G → Z) (p : G → ℝ) : ∑ z, fiberSum f p z = ∑ g, p g :=
  Finset.sum_fiberwise _ _ _

/-- The outcome probabilities sum to the total weight. -/
theorem sum_outcomeMass [Fintype Z] (w : T → ℝ) (f : T → G → Z) (p : G → ℝ) :
    ∑ z, outcomeMass w f p z = (∑ t, w t) * ∑ g, p g := by
  unfold outcomeMass
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sum, sum_fiberSum]

/-- If an averaged probability is zero, then its derivative is zero. -/
theorem outcomeMass_eq_zero_of {w : T → ℝ} (hw : ∀ t, 0 ≤ w t) {p y : G → ℝ}
    (hp : ∀ g, 0 ≤ p g) (f : T → G → Z) (z : Z)
    (hy : ∀ t, fiberSum (f t) p z = 0 → fiberSum (f t) y z = 0)
    (h0 : outcomeMass w f p z = 0) : outcomeMass w f y z = 0 := by
  have h := (sum_eq_zero_iff_of_nonneg fun t _ =>
    mul_nonneg (hw t) (fiberSum_nonneg hp (f t) z)).1 h0
  refine sum_eq_zero fun t ht => ?_
  rcases mul_eq_zero.1 (h t ht) with h1 | h1
  · rw [h1, zero_mul]
  · rw [hy t h1, mul_zero]

/-- Reduction to one family of the other labels: a bound for each `t` can be averaged. -/
theorem averaged_le [Fintype Z] {w : T → ℝ} (hw : ∀ t, 0 ≤ w t) {p y : G → ℝ}
    (hp : ∀ g, 0 ≤ p g) (f : T → G → Z)
    (hy : ∀ t z, fiberSum (f t) p z = 0 → fiberSum (f t) y z = 0) (A : T → ℝ)
    (hA : ∀ t, ∑ z, fiberSum (f t) y z ^ 2 / fiberSum (f t) p z ≤ A t) :
    ∑ z, outcomeMass w f y z ^ 2 / outcomeMass w f p z ≤ ∑ t, w t * A t := by
  calc ∑ z, outcomeMass w f y z ^ 2 / outcomeMass w f p z
      ≤ ∑ z, ∑ t, w t * (fiberSum (f t) y z ^ 2 / fiberSum (f t) p z) :=
        sum_le_sum fun z _ => sq_sum_div_le univ w (fun t => fiberSum (f t) y z)
          (fun t => fiberSum (f t) p z) (fun t _ => hw t)
          (fun t _ => fiberSum_nonneg hp (f t) z) (fun t _ => hy t z)
    _ = ∑ t, w t * ∑ z, fiberSum (f t) y z ^ 2 / fiberSum (f t) p z := by
        rw [sum_comm]; simp_rw [mul_sum]
    _ ≤ ∑ t, w t * A t := sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hA t) (hw t)

/-- One quotient: `|y| ≤ C min(q, 1 - q)` gives `y ^ 2 / q ≤ C ^ 2 min(q, 1 - q)`. -/
theorem sq_div_le_min {y q C : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (h : |y| ≤ C * min q (1 - q)) :
    y ^ 2 / q ≤ C ^ 2 * min q (1 - q) := by
  have hm : 0 ≤ min q (1 - q) := le_min h0 (by linarith)
  refine div_le_of_le_mul₀ h0 (by positivity) ?_
  calc y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    _ ≤ (C * min q (1 - q)) ^ 2 := pow_le_pow_left₀ (abs_nonneg y) h 2
    _ = C ^ 2 * min q (1 - q) * min q (1 - q) := by ring
    _ ≤ C ^ 2 * min q (1 - q) * q :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)

/-- The influence argument of Proposition 4.2 (c): at most one outcome is possible without a
visible wall, so the sum of the minima is at most twice the probability of `V`. -/
theorem sum_min_le [Fintype Z] {p : G → ℝ} (hp : ∀ g, 0 ≤ p g) (hsum : ∑ g, p g = 1)
    (f : G → Z) (V : G → Prop) [DecidablePred V]
    (hV : ∀ g g', f g ≠ f g' → V g ∨ V g') :
    ∑ z, min (fiberSum f p z) (1 - fiberSum f p z) ≤ 2 * ∑ g with V g, p g := by
  have htot : ∑ z, fiberSum f p z = 1 := by rw [sum_fiberSum, hsum]
  by_cases hall : ∀ g, V g
  · have hVall : ∑ g with V g, p g = 1 := by
      rw [filter_true_of_mem fun g _ => hall g, hsum]
    calc ∑ z, min (fiberSum f p z) (1 - fiberSum f p z)
        ≤ ∑ z, fiberSum f p z := sum_le_sum fun z _ => min_le_left _ _
      _ ≤ 2 * ∑ g with V g, p g := by rw [htot, hVall]; norm_num
  · push Not at hall
    obtain ⟨g₀, hg₀⟩ := hall
    have hout : 1 - fiberSum f p (f g₀) ≤ ∑ g with V g, p g := by
      have hsplit := sum_filter_add_sum_filter_not univ (fun g => f g = f g₀) p
      rw [hsum] at hsplit
      have hle : ∑ g with ¬ f g = f g₀, p g ≤ ∑ g with V g, p g := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun g _ _ => hp g
        intro g hg
        simp only [mem_filter, mem_univ, true_and] at hg ⊢
        exact (hV g g₀ hg).resolve_right hg₀
      unfold fiberSum
      linarith
    classical
    have hz := add_sum_erase univ (fun z => fiberSum f p z) (mem_univ (f g₀))
    have hrest : ∑ z ∈ univ.erase (f g₀), min (fiberSum f p z) (1 - fiberSum f p z)
        ≤ ∑ z ∈ univ.erase (f g₀), fiberSum f p z := sum_le_sum fun z _ => min_le_left _ _
    rw [← add_sum_erase univ (fun z => min (fiberSum f p z) (1 - fiberSum f p z))
      (mem_univ (f g₀))]
    have hmin := min_le_right (fiberSum f p (f g₀)) (1 - fiberSum f p (f g₀))
    linarith

/-- The inequality for one family `t` of the other labels. -/
theorem single_family_le [Fintype Z] {p y : G → ℝ} {C : ℝ} (hp : ∀ g, 0 ≤ p g)
    (hsum : ∑ g, p g = 1)
    (hC : ∀ S : Finset G, |∑ g ∈ S, y g| ≤ C * min (∑ g ∈ S, p g) (1 - ∑ g ∈ S, p g))
    (f : G → Z) (V : G → Prop) [DecidablePred V]
    (hV : ∀ g g', f g ≠ f g' → V g ∨ V g') :
    ∑ z, fiberSum f y z ^ 2 / fiberSum f p z ≤ 2 * C ^ 2 * ∑ g with V g, p g := by
  calc ∑ z, fiberSum f y z ^ 2 / fiberSum f p z
      ≤ ∑ z, C ^ 2 * min (fiberSum f p z) (1 - fiberSum f p z) :=
        sum_le_sum fun z _ => sq_div_le_min (fiberSum_nonneg hp f z)
          (hsum ▸ sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun g _ _ => hp g) (hC _)
    _ = C ^ 2 * ∑ z, min (fiberSum f p z) (1 - fiberSum f p z) := by rw [mul_sum]
    _ ≤ C ^ 2 * (2 * ∑ g with V g, p g) :=
        mul_le_mul_of_nonneg_left (sum_min_le hp hsum f V hV) (sq_nonneg C)
    _ = 2 * C ^ 2 * ∑ g with V g, p g := by ring

/-- The derivative estimate gives the zero condition of the convexity step. -/
theorem fiberSum_eq_zero_of_bound {p y : G → ℝ} {C : ℝ}
    (hC : ∀ S : Finset G, |∑ g ∈ S, y g| ≤ C * min (∑ g ∈ S, p g) (1 - ∑ g ∈ S, p g))
    (f : G → Z) (z : Z) (h0 : fiberSum f p z = 0) : fiberSum f y z = 0 := by
  have h := hC (univ.filter fun g => f g = z)
  unfold fiberSum at h0 ⊢
  rw [h0, sub_zero, min_eq_left zero_le_one, mul_zero] at h
  exact abs_nonpos_iff.1 h

/-- **The finite inequality, algebraic form.** Here `y g` stands for the derivative of `p g`. -/
theorem averaged_cost_le [Fintype Z] {w : T → ℝ} (hw : ∀ t, 0 ≤ w t) {p y : G → ℝ} {C : ℝ}
    (hp : ∀ g, 0 ≤ p g) (hsum : ∑ g, p g = 1)
    (hC : ∀ S : Finset G, |∑ g ∈ S, y g| ≤ C * min (∑ g ∈ S, p g) (1 - ∑ g ∈ S, p g))
    (f : T → G → Z) (V : T → G → Prop) [∀ t, DecidablePred (V t)]
    (hV : ∀ t g g', f t g ≠ f t g' → V t g ∨ V t g') :
    ∑ z, outcomeMass w f y z ^ 2 / outcomeMass w f p z
      ≤ 2 * C ^ 2 * ∑ t, w t * ∑ g with V t g, p g := by
  refine (averaged_le hw hp f (fun t z => fiberSum_eq_zero_of_bound hC (f t) z) _
    fun t => single_family_le hp hsum hC (f t) (V t) (hV t)).trans (le_of_eq ?_)
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by ring

end Fiber

section Deriv

variable {T G Z : Type*} [Fintype T] [Fintype G] [DecidableEq Z]

theorem hasDerivAt_fiberSum {p : G → ℝ → ℝ} {p' : G → ℝ} {x : ℝ}
    (h : ∀ g, HasDerivAt (p g) (p' g) x) (f : G → Z) (z : Z) :
    HasDerivAt (fun m => fiberSum f (fun g => p g m) z) (fiberSum f p' z) x := by
  unfold fiberSum
  exact HasDerivAt.fun_sum fun g _ => h g

/-- The weights `w` do not depend on the varied parameter. -/
theorem hasDerivAt_outcomeMass {p : G → ℝ → ℝ} {p' : G → ℝ} {x : ℝ}
    (h : ∀ g, HasDerivAt (p g) (p' g) x) (w : T → ℝ) (f : T → G → Z) (z : Z) :
    HasDerivAt (fun m => outcomeMass w f (fun g => p g m) z) (outcomeMass w f p' z) x := by
  unfold outcomeMass
  exact HasDerivAt.fun_sum fun t _ => (hasDerivAt_fiberSum h (f t) z).const_mul (w t)

/-- The derivative estimate for all sets of labels, as in Lemma 3.2 (b), at the point `x`. -/
def DerivBound (p : G → ℝ → ℝ) (C x : ℝ) : Prop :=
  ∀ S : Finset G, |deriv (fun m => ∑ g ∈ S, p g m) x|
    ≤ C * min (∑ g ∈ S, p g x) (1 - ∑ g ∈ S, p g x)

omit [Fintype G] in
theorem DerivBound.sum_deriv {p : G → ℝ → ℝ} {C x : ℝ} (h : DerivBound p C x)
    (hd : ∀ g, DifferentiableAt ℝ (p g) x) (S : Finset G) :
    |∑ g ∈ S, deriv (p g) x| ≤ C * min (∑ g ∈ S, p g x) (1 - ∑ g ∈ S, p g x) := by
  have := h S
  rwa [deriv_fun_sum fun g _ => hd g] at this

/-- **Proposition 4.2 (c), the finite calculus inequality.** -/
theorem measurement_cost [Fintype Z] {w : T → ℝ} (hw : ∀ t, 0 ≤ w t) {p : G → ℝ → ℝ} {C x : ℝ}
    (hd : ∀ g, DifferentiableAt ℝ (p g) x) (hp : ∀ g, 0 ≤ p g x) (hsum : ∑ g, p g x = 1)
    (hC : DerivBound p C x) (f : T → G → Z) (V : T → G → Prop) [∀ t, DecidablePred (V t)]
    (hV : ∀ t g g', f t g ≠ f t g' → V t g ∨ V t g') :
    ∑ z, deriv (fun m => outcomeMass w f (fun g => p g m) z) x ^ 2
        / outcomeMass w f (fun g => p g x) z
      ≤ 2 * C ^ 2 * ∑ t, w t * ∑ g with V t g, p g x := by
  simp_rw [fun z => (hasDerivAt_outcomeMass (fun g => (hd g).hasDerivAt) w f z).deriv]
  exact averaged_cost_le hw hp hsum (hC.sum_deriv hd) f V hV

/-- Where an averaged probability vanishes, its derivative vanishes. -/
theorem deriv_outcomeMass_eq_zero {w : T → ℝ} (hw : ∀ t, 0 ≤ w t) {p : G → ℝ → ℝ} {C x : ℝ}
    (hd : ∀ g, DifferentiableAt ℝ (p g) x) (hp : ∀ g, 0 ≤ p g x) (hC : DerivBound p C x)
    (f : T → G → Z) (z : Z) (h0 : outcomeMass w f (fun g => p g x) z = 0) :
    deriv (fun m => outcomeMass w f (fun g => p g m) z) x = 0 := by
  rw [(hasDerivAt_outcomeMass (fun g => (hd g).hasDerivAt) w f z).deriv]
  exact outcomeMass_eq_zero_of hw hp f z
    (fun t => fiberSum_eq_zero_of_bound (hC.sum_deriv hd) (f t) z) h0

end Deriv

section TwoLabels

variable {T Z : Type*} [Fintype T] [DecidableEq Z]

theorem fiberSum_fin_two (f : Fin 2 → Z) (p : Fin 2 → ℝ) (z : Z) :
    fiberSum f p z = (if f 0 = z then p 0 else 0) + (if f 1 = z then p 1 else 0) := by
  unfold fiberSum
  rw [sum_filter, Fin.sum_univ_two]

/-- The zero condition for two labels. -/
theorem two_label_zero {p y : Fin 2 → ℝ} {K : ℝ} (hp : ∀ g, 0 ≤ p g) (hy : y 0 + y 1 = 0)
    (h0 : y 0 ^ 2 ≤ K * p 0 ^ 2) (h1 : y 1 ^ 2 ≤ K * (p 1 * p 0)) (f : Fin 2 → Z) (z : Z)
    (hz : fiberSum f p z = 0) : fiberSum f y z = 0 := by
  rw [fiberSum_fin_two] at hz ⊢
  have a0 := hp 0
  have a1 := hp 1
  by_cases c0 : f 0 = z <;> by_cases c1 : f 1 = z <;> simp only [c0, c1, ite_true, ite_false,
    add_zero, zero_add] at hz ⊢
  · exact hy
  · rw [hz] at h0
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using h0) (sq_nonneg _))
  · rw [hz] at h1
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using h1) (sq_nonneg _))

/-- One family of the other labels in Lemma 7.10. -/
theorem two_label_single [Fintype Z] {p y : Fin 2 → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hp : ∀ g, 0 ≤ p g) (hy : y 0 + y 1 = 0)
    (h0 : y 0 ^ 2 ≤ K * p 0 ^ 2) (h1 : y 1 ^ 2 ≤ K * (p 1 * p 0)) (f : Fin 2 → Z)
    (V : Prop) [Decidable V] (hV : f 0 ≠ f 1 → V ∨ y = 0) :
    ∑ z, fiberSum f y z ^ 2 / fiberSum f p z ≤ 2 * K * if V then p 0 else 0 := by
  have hR : 0 ≤ 2 * K * if V then p 0 else 0 := by
    have := hp 0
    split_ifs <;> positivity
  by_cases heq : f 0 = f 1
  · have hz : ∀ z, fiberSum f y z = 0 := by
      intro z
      rw [fiberSum_fin_two, ← heq]
      split_ifs
      · exact hy
      · simp
    simpa [hz] using hR
  · rcases hV heq with hv | hv
    · rw [ite_eq_left hv, sum_eq_add (f 0) (f 1) heq]
      · have e0 : ∀ q : Fin 2 → ℝ, fiberSum f q (f 0) = q 0 := fun q => by
          rw [fiberSum_fin_two, ite_eq_left rfl, ite_eq_right (Ne.symm heq), add_zero]
        have e1 : ∀ q : Fin 2 → ℝ, fiberSum f q (f 1) = q 1 := fun q => by
          rw [fiberSum_fin_two, ite_eq_right heq, ite_eq_left rfl, zero_add]
        rw [e0, e0, e1, e1]
        have b0 : y 0 ^ 2 / p 0 ≤ K * p 0 :=
          div_le_of_le_mul₀ (hp 0) (mul_nonneg hK (hp 0)) (by linarith [h0, sq (p 0)])
        have b1 : y 1 ^ 2 / p 1 ≤ K * p 0 :=
          div_le_of_le_mul₀ (hp 1) (mul_nonneg hK (hp 0)) (by linarith [h1])
        linarith
      · rintro z - ⟨hz0, hz1⟩
        rw [fiberSum_fin_two, ite_eq_right (Ne.symm hz0), ite_eq_right (Ne.symm hz1)]
        simp
      · intro h; exact absurd (mem_univ _) h
      · intro h; exact absurd (mem_univ _) h
    · subst hv
      simpa [fiberSum] using hR

/-- **Lemma 7.10, the finite inequality, algebraic form.** Only the label `0` is counted on the
right side. The influence implication may fail where both derivatives are zero. -/
theorem two_label_averaged_le [Fintype Z] {w : T → ℝ} (hw : ∀ t, 0 ≤ w t) {p y : Fin 2 → ℝ}
    {K : ℝ} (hK : 0 ≤ K) (hp : ∀ g, 0 ≤ p g) (hy : y 0 + y 1 = 0)
    (h0 : y 0 ^ 2 ≤ K * p 0 ^ 2) (h1 : y 1 ^ 2 ≤ K * (p 1 * p 0)) (f : T → Fin 2 → Z)
    (V : T → Prop) [DecidablePred V] (hV : ∀ t, f t 0 ≠ f t 1 → V t ∨ y = 0) :
    ∑ z, outcomeMass w f y z ^ 2 / outcomeMass w f p z
      ≤ 2 * K * ∑ t, w t * if V t then p 0 else 0 := by
  refine (averaged_le hw hp f (fun t z => two_label_zero hp hy h0 h1 (f t) z) _
    fun t => two_label_single hK hp hy h0 h1 (f t) (V t) (hV t)).trans (le_of_eq ?_)
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by ring

/-- **Lemma 7.10, the finite calculus inequality.** -/
theorem two_label_cost [Fintype Z] {w : T → ℝ} (hw : ∀ t, 0 ≤ w t) {p : Fin 2 → ℝ → ℝ}
    {K x : ℝ} (hK : 0 ≤ K) (hd : ∀ g, DifferentiableAt ℝ (p g) x) (hp : ∀ g, 0 ≤ p g x)
    (hsum : ∀ m, p 0 m + p 1 m = 1)
    (h0 : deriv (p 0) x ^ 2 ≤ K * p 0 x ^ 2) (h1 : deriv (p 1) x ^ 2 ≤ K * (p 1 x * p 0 x))
    (f : T → Fin 2 → Z) (V : T → Prop) [DecidablePred V]
    (hV : ∀ t, f t 0 ≠ f t 1 → V t ∨ ∀ g, deriv (p g) x = 0) :
    ∑ z, deriv (fun m => outcomeMass w f (fun g => p g m) z) x ^ 2
        / outcomeMass w f (fun g => p g x) z
      ≤ 2 * K * ∑ t, w t * if V t then p 0 x else 0 := by
  have hy : deriv (p 0) x + deriv (p 1) x = 0 := by
    rw [← deriv_fun_add (hd 0) (hd 1)]
    simp [hsum]
  simp_rw [fun z => (hasDerivAt_outcomeMass (fun g => (hd g).hasDerivAt) w f z).deriv]
  exact two_label_averaged_le (p := fun g => p g x) (y := fun g => deriv (p g) x) hw hK hp hy
    h0 h1 f V fun t ht => (hV t ht).imp_right funext

end TwoLabels

end QuantumVDW.Measurement
