module

-- QuantumVDW/Surface.lean : the arithmetic of the theorem "Volume and surface energy".
-- version 0.10 — 20261226 : strict splits, all numbers, good numbers.

public import Mathlib

/-!
# Volume and surface energy: the two arithmetic steps

Here `d ≥ 2` is the dimension, `γ` is the inverse range of the force, `E N` is the energy of `N`
particles and `s N = E N - μ * N` is the surface energy.

* `exists_strict_split` : the two bounds of the theorem give in each interval `(N₀, C' * N₀]` with
  `N₀ ≥ γ ^ (-d)` a number `N` with `E N < E k + E (N - k)` for all `0 < k < N`.
  Here `C' = (C / c) ^ d + 1`.
* `all_numbers` : a bound of the surface energy for one number in each interval `[a * n, n]` gives
  the upper bound for all numbers, with a constant that depends only on `d, a, A, B, L`.
* `good_of_multiples` : good numbers for all cubes whose side is a multiple of `l ≤ 1 / γ` give
  good numbers in the intervals `[a * n, n]`.
* `volume_and_surface` : all of this together, with one constant `C` as in the paper.
-/

@[expose] public section

namespace QuantumVDW.Surface

/-! ### Powers -/

lemma exponent_pos {d : ℕ} (hd : 2 ≤ d) : 0 < ((d : ℝ) - 1) / d := by
  have hdr : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_pos (by linarith) (by linarith)

/-- `x ^ ((d - 1) / d) * x ^ (1 / d) = x`. -/
lemma rpow_mul_root {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    x ^ (((d : ℝ) - 1) / d) * x ^ ((d : ℝ)⁻¹) = x := by
  have hdr : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  rw [← Real.rpow_add_of_nonneg hx (exponent_pos hd).le (by positivity)]
  have hsum : ((d : ℝ) - 1) / d + (d : ℝ)⁻¹ = 1 := by
    field_simp
    ring
  rw [hsum, Real.rpow_one]

lemma root_pow {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) : (x ^ ((d : ℝ)⁻¹)) ^ d = x :=
  Real.rpow_inv_natCast_pow hx (by omega)

/-- If `N₀ ≥ γ ^ (-d)`, then `N₀ ^ (1 / d) ≥ 1 / γ`. -/
lemma one_le_mul_root {d : ℕ} (hd : 2 ≤ d) {γ N₀ : ℝ} (hγ : 0 < γ) (hN₀ : (γ ^ d)⁻¹ ≤ N₀) :
    1 ≤ γ * N₀ ^ ((d : ℝ)⁻¹) := by
  have hroot : γ⁻¹ ≤ N₀ ^ ((d : ℝ)⁻¹) := by
    have hmono := Real.rpow_le_rpow (by positivity) hN₀ (by positivity : (0 : ℝ) ≤ (d : ℝ)⁻¹)
    rwa [← inv_pow, Real.pow_rpow_inv_natCast (by positivity) (by omega)] at hmono
  calc (1 : ℝ) = γ * γ⁻¹ := (mul_inv_cancel₀ hγ.ne').symm
    _ ≤ γ * N₀ ^ ((d : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hroot hγ.le

lemma one_le_threshold {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) : 1 ≤ (γ ^ d)⁻¹ :=
  (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hγ.le hγ1)

/-- Below `N₀` the surface term is at least linear: `min k (k ^ ((d-1)/d) / γ)` is at least
`k * N₀ ^ (-1/d) / γ`. -/
lemma linear_le_min {d : ℕ} (hd : 2 ≤ d) {γ N₀ x : ℝ} (hγ : 0 < γ) (hN₀ : (γ ^ d)⁻¹ ≤ N₀)
    (hx : 0 ≤ x) (hxN : x ≤ N₀) :
    (γ * N₀ ^ ((d : ℝ)⁻¹))⁻¹ * x ≤ min x (x ^ (((d : ℝ) - 1) / d) / γ) := by
  have hone := one_le_mul_root hd hγ hN₀
  have hN₀pos : 0 < N₀ := lt_of_lt_of_le (by positivity) hN₀
  have hrootpos : 0 < N₀ ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos hN₀pos _
  refine le_min ?_ ?_
  · exact mul_le_of_le_one_left hx (inv_le_one_of_one_le₀ hone)
  · have hroot : x ^ ((d : ℝ)⁻¹) ≤ N₀ ^ ((d : ℝ)⁻¹) :=
      Real.rpow_le_rpow hx hxN (by positivity)
    have hxle : x ≤ x ^ (((d : ℝ) - 1) / d) * N₀ ^ ((d : ℝ)⁻¹) := by
      calc x = x ^ (((d : ℝ) - 1) / d) * x ^ ((d : ℝ)⁻¹) := (rpow_mul_root hd hx).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg hx _)
    calc (γ * N₀ ^ ((d : ℝ)⁻¹))⁻¹ * x
        ≤ (γ * N₀ ^ ((d : ℝ)⁻¹))⁻¹ * (x ^ (((d : ℝ) - 1) / d) * N₀ ^ ((d : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left hxle (by positivity)
      _ = x ^ (((d : ℝ) - 1) / d) / γ := by field_simp

/-! ### The strict inequality -/

/-- A linear lower bound for the numbers up to `N₀` passes to all numbers up to `M`, if each number
between `N₀` and `M` has a split that costs nothing. -/
lemma linear_lower_of_splits {s : ℕ → ℝ} {b N₀ M : ℝ}
    (hsmall : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ N₀ → b * n ≤ s n)
    (hsplit : ∀ n : ℕ, N₀ < n → (n : ℝ) ≤ M → ∃ k, 0 < k ∧ k < n ∧ s k + s (n - k) ≤ s n) :
    ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ M → b * n ≤ s n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hnM
    rcases le_or_gt (n : ℝ) N₀ with hle | hgt
    · exact hsmall n hn hle
    · obtain ⟨k, hk0, hkn, hk⟩ := hsplit n hgt hnM
      have hkr : (k : ℝ) ≤ n := by exact_mod_cast hkn.le
      have hk0r : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hsub : ((n - k : ℕ) : ℝ) = n - k := Nat.cast_sub hkn.le
      have hfirst := ih k hkn hk0 (hkr.trans hnM)
      have hsecond := ih (n - k) (by omega) (by omega) (by rw [hsub]; linarith)
      rw [hsub] at hsecond
      calc b * n = b * k + b * (n - k) := by ring
        _ ≤ s k + s (n - k) := add_le_add hfirst hsecond
        _ ≤ s n := hk

/-- The last step in the paper: a linear lower bound with the slope `c * N₀ ^ (-1/d) / γ` and the
upper bound of the surface energy hold together only for `n ≤ (C / c) ^ d * N₀`. -/
lemma le_of_linear_le_surface {d : ℕ} (hd : 2 ≤ d) {γ c C N₀ x : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (hN₀ : 0 < N₀) (hx : 0 < x)
    (hle : c * (γ * N₀ ^ ((d : ℝ)⁻¹))⁻¹ * x ≤ C * (x ^ (((d : ℝ) - 1) / d) / γ)) :
    x ≤ (C / c) ^ d * N₀ := by
  have hR : 0 < N₀ ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos hN₀ _
  have hS : 0 < x ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos hx _
  have hP : 0 < x ^ (((d : ℝ) - 1) / d) := Real.rpow_pos_of_pos hx _
  have hmul := rpow_mul_root hd hx.le
  have hRpow := root_pow hd hN₀.le
  have hSpow := root_pow hd hx.le
  generalize N₀ ^ ((d : ℝ)⁻¹) = R at *
  generalize x ^ ((d : ℝ)⁻¹) = S at *
  generalize x ^ (((d : ℝ) - 1) / d) = P at *
  have hcancel : c * S ≤ C * R := by
    have hfac : 0 < P / (γ * R) := by positivity
    refine le_of_mul_le_mul_left ?_ hfac
    calc P / (γ * R) * (c * S) = c * (γ * R)⁻¹ * (P * S) := by field_simp
      _ = c * (γ * R)⁻¹ * x := by rw [hmul]
      _ ≤ C * (P / γ) := hle
      _ = P / (γ * R) * (C * R) := by field_simp
  have hSR : S ≤ C / c * R := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  calc x = S ^ d := hSpow.symm
    _ ≤ (C / c * R) ^ d := pow_le_pow_left₀ hS.le hSR d
    _ = (C / c) ^ d * N₀ := by rw [mul_pow, hRpow]

/-- **The strict inequality**, with the constant of the paper. The bounds are needed only for
`N ≥ 1`, and `E` need not be subadditive. The assumption `0 < C` is not needed, it follows. -/
theorem exists_strict_split {d : ℕ} (hd : 2 ≤ d) {γ c C μ N₀ : ℝ} {E : ℕ → ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hc : 0 < c)
    (hE : ∀ N : ℕ, 1 ≤ N →
      c * min (N : ℝ) ((N : ℝ) ^ (((d : ℝ) - 1) / d) / γ) ≤ E N - μ * N ∧
      E N - μ * N ≤ C * min (N : ℝ) ((N : ℝ) ^ (((d : ℝ) - 1) / d) / γ))
    (hN₀ : (γ ^ d)⁻¹ ≤ N₀) :
    ∃ N : ℕ, N₀ < N ∧ (N : ℝ) ≤ ((C / c) ^ d + 1) * N₀ ∧
      ∀ k : ℕ, 0 < k → k < N → E N < E k + E (N - k) := by
  have hN₀1 : 1 ≤ N₀ := (one_le_threshold hγ hγ1).trans hN₀
  have hN₀pos : 0 < N₀ := by linarith
  have hcC : c ≤ C := by
    obtain ⟨hlow, hup⟩ := hE 1 le_rfl
    have hmin : 0 < min ((1 : ℕ) : ℝ) (((1 : ℕ) : ℝ) ^ (((d : ℝ) - 1) / d) / γ) := by
      rw [Nat.cast_one, Real.one_rpow]
      exact lt_min one_pos (by positivity)
    exact le_of_mul_le_mul_right (hlow.trans hup) hmin
  have hCpos : 0 < C := hc.trans_le hcC
  have hratio : 1 ≤ (C / c) ^ d := one_le_pow₀ ((one_le_div hc).2 hcC)
  by_contra! hnone
  -- the first number above `(C / c) ^ d * N₀`
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, N₁ = ⌊(C / c) ^ d * N₀⌋₊ + 1 := ⟨_, rfl⟩
  have hN₁gt : (C / c) ^ d * N₀ < N₁ := by
    rw [hN₁]; push_cast; exact Nat.lt_floor_add_one _
  have hN₁le : (N₁ : ℝ) ≤ ((C / c) ^ d + 1) * N₀ := by
    have hfloor := Nat.floor_le (by positivity : 0 ≤ (C / c) ^ d * N₀)
    rw [hN₁]; push_cast; linarith
  have hlinear := linear_lower_of_splits (s := fun n => E n - μ * n)
    (b := c * (γ * N₀ ^ ((d : ℝ)⁻¹))⁻¹) (N₀ := N₀) (M := ((C / c) ^ d + 1) * N₀)
    (fun n hn hle => by
      have hmin := linear_le_min hd hγ hN₀ (Nat.cast_nonneg n) hle
      calc c * (γ * N₀ ^ ((d : ℝ)⁻¹))⁻¹ * n = c * ((γ * N₀ ^ ((d : ℝ)⁻¹))⁻¹ * n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hmin hc.le
        _ ≤ _ := (hE n hn).1)
    (fun n hgt hle => by
      obtain ⟨k, hk0, hkn, hk⟩ := hnone n hgt hle
      refine ⟨k, hk0, hkn, ?_⟩
      have hsub : ((n - k : ℕ) : ℝ) = n - k := Nat.cast_sub hkn.le
      simp only [hsub]
      linarith)
    N₁ (by omega) hN₁le
  have hsurface : c * (γ * N₀ ^ ((d : ℝ)⁻¹))⁻¹ * N₁ ≤
      C * ((N₁ : ℝ) ^ (((d : ℝ) - 1) / d) / γ) :=
    hlinear.trans (((hE N₁ (by omega)).2).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hCpos.le))
  have hN₁pos : (0 : ℝ) < N₁ := by rw [hN₁]; positivity
  exact absurd (le_of_linear_le_surface hd hγ hc hN₀pos hN₁pos hsurface) (not_le.2 hN₁gt)

/-- **The strict inequality**, uniform in `γ`, `μ` and `E`: `C'` depends only on `d, c, C`. -/
theorem exists_uniform_strict_split {d : ℕ} (hd : 2 ≤ d) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (γ μ : ℝ) (E : ℕ → ℝ), 0 < γ → γ ≤ 1 →
      (∀ N : ℕ, 1 ≤ N →
        c * min (N : ℝ) ((N : ℝ) ^ (((d : ℝ) - 1) / d) / γ) ≤ E N - μ * N ∧
        E N - μ * N ≤ C * min (N : ℝ) ((N : ℝ) ^ (((d : ℝ) - 1) / d) / γ)) →
      ∀ N₀ : ℝ, (γ ^ d)⁻¹ ≤ N₀ →
        ∃ N : ℕ, N₀ < N ∧ (N : ℝ) ≤ C' * N₀ ∧
          ∀ k : ℕ, 0 < k → k < N → E N < E k + E (N - k) :=
  ⟨(C / c) ^ d + 1, by positivity, fun _ _ _ hγ hγ1 hE _ hN₀ =>
    exists_strict_split hd hγ hγ1 hc hE hN₀⟩

/-! ### All numbers -/

/-- Below `L * γ ^ (-d)` the linear bound is a surface bound. -/
lemma le_surface_of_small {d : ℕ} (hd : 2 ≤ d) {γ L x : ℝ} (hγ : 0 < γ) (hL : 0 < L)
    (hx : 0 ≤ x) (hxL : x ≤ L * (γ ^ d)⁻¹) :
    x ≤ L ^ ((d : ℝ)⁻¹) * (x ^ (((d : ℝ) - 1) / d) / γ) := by
  have hroot : x ^ ((d : ℝ)⁻¹) ≤ L ^ ((d : ℝ)⁻¹) * γ⁻¹ := by
    have hmono := Real.rpow_le_rpow hx hxL (by positivity : (0 : ℝ) ≤ (d : ℝ)⁻¹)
    rwa [Real.mul_rpow hL.le (by positivity), ← inv_pow,
      Real.pow_rpow_inv_natCast (by positivity) (by omega)] at hmono
  calc x = x ^ (((d : ℝ) - 1) / d) * x ^ ((d : ℝ)⁻¹) := (rpow_mul_root hd hx).symm
    _ ≤ x ^ (((d : ℝ) - 1) / d) * (L ^ ((d : ℝ)⁻¹) * γ⁻¹) :=
      mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg hx _)
    _ = _ := by ring

/-- **All numbers.** A linear bound for all numbers and a surface bound for one number in each
interval `[a * n, n]` with `n ≥ L * γ ^ (-d)` give the upper bound of the theorem. The constant
does not depend on `γ` and `s`. The value `s 0 = 0` is not needed as an assumption, the linear bound
gives `s 0 ≤ 0`. Also `γ ≤ 1` and `1 ≤ L` are not needed. -/
theorem all_numbers {d : ℕ} (hd : 2 ≤ d) {a A B L : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hA : 0 < A) (hB : 0 < B) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (γ : ℝ) (s : ℕ → ℝ), 0 < γ → Subadditive s →
      (∀ n : ℕ, s n ≤ A * n) →
      (∀ n : ℕ, L * (γ ^ d)⁻¹ ≤ n → ∃ k : ℕ, a * n ≤ k ∧ k ≤ n ∧
        s k ≤ B * ((n : ℝ) ^ (((d : ℝ) - 1) / d) / γ)) →
      ∀ n : ℕ, s n ≤ C * min (n : ℝ) ((n : ℝ) ^ (((d : ℝ) - 1) / d) / γ) := by
  have hθ := exponent_pos hd
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (1 - a) ^ (((d : ℝ) - 1) / d) := ⟨_, rfl⟩
  have hq1 : q < 1 := hq ▸ Real.rpow_lt_one (by linarith) (by linarith) hθ
  have hq1' : 0 < 1 - q := by linarith
  have hAL : 0 < A * L ^ ((d : ℝ)⁻¹) := mul_pos hA (Real.rpow_pos_of_pos hL _)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = A * L ^ ((d : ℝ)⁻¹) + B / (1 - q) := ⟨_, rfl⟩
  have hBq : 0 < B / (1 - q) := div_pos hB hq1'
  have hDpos : 0 < D := by rw [hD]; positivity
  have hDgeo : B + D * q ≤ D := by
    have hBD : B ≤ D * (1 - q) := by
      rw [← div_le_iff₀ hq1', hD]; linarith
    linarith
  refine ⟨max A D, lt_max_of_lt_left hA, ?_⟩
  intro γ s hγ hsub hlin hgood
  have hsurface : ∀ n : ℕ, s n ≤ D * ((n : ℝ) ^ (((d : ℝ) - 1) / d) / γ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hterm : 0 ≤ (n : ℝ) ^ (((d : ℝ) - 1) / d) / γ :=
        div_nonneg (Real.rpow_nonneg hn0 _) hγ.le
      rcases lt_or_ge (n : ℝ) (L * (γ ^ d)⁻¹) with hsmall | hlarge
      · calc s n ≤ A * n := hlin n
          _ ≤ A * (L ^ ((d : ℝ)⁻¹) * ((n : ℝ) ^ (((d : ℝ) - 1) / d) / γ)) :=
            mul_le_mul_of_nonneg_left (le_surface_of_small hd hγ hL hn0 hsmall.le) hA.le
          _ = A * L ^ ((d : ℝ)⁻¹) * ((n : ℝ) ^ (((d : ℝ) - 1) / d) / γ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hD]; linarith) hterm
      · obtain ⟨k, hak, hkn, hk⟩ := hgood n hlarge
        have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hlarge
        have hkpos : 0 < k := by
          have hkr : (0 : ℝ) < k := lt_of_lt_of_le (mul_pos ha hnpos) hak
          exact_mod_cast hkr
        have hcast : ((n - k : ℕ) : ℝ) = n - k := Nat.cast_sub hkn
        have hrest := ih (n - k) (by omega)
        have hpow : ((n - k : ℕ) : ℝ) ^ (((d : ℝ) - 1) / d) ≤
            q * (n : ℝ) ^ (((d : ℝ) - 1) / d) := by
          rw [hq, ← Real.mul_rpow (by linarith) hn0]
          refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hθ.le
          rw [hcast]; linarith
        have hsplit : s n ≤ s k + s (n - k) := by
          have hadd := hsub k (n - k)
          rwa [Nat.add_sub_cancel' hkn] at hadd
        calc s n ≤ s k + s (n - k) := hsplit
          _ ≤ B * ((n : ℝ) ^ (((d : ℝ) - 1) / d) / γ) +
              D * (q * (n : ℝ) ^ (((d : ℝ) - 1) / d) / γ) := by
            refine add_le_add hk (hrest.trans (mul_le_mul_of_nonneg_left ?_ hDpos.le))
            exact div_le_div_of_nonneg_right hpow hγ.le
          _ = (B + D * q) * ((n : ℝ) ^ (((d : ℝ) - 1) / d) / γ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hDgeo hterm
  intro n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hterm : 0 ≤ (n : ℝ) ^ (((d : ℝ) - 1) / d) / γ :=
    div_nonneg (Real.rpow_nonneg hn0 _) hγ.le
  rw [mul_min_of_nonneg _ _ (hA.le.trans (le_max_left A D))]
  exact le_min ((hlin n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0))
    ((hsurface n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hterm))

/-! ### Good numbers from the cubes -/

/-- **A multiple of `l` of the right size.** If `x ≥ 2 / γ` and `l ≤ 1 / γ`, there is a multiple of
`l` between `x / 2` and `x`. -/
lemma exists_multiple {γ l x : ℝ} (hγ : 0 < γ) (hl : 0 < l) (hlγ : l ≤ γ⁻¹) (hx : 2 * γ⁻¹ ≤ x) :
    ∃ j : ℕ, x / 2 ≤ j * l ∧ j * l ≤ x := by
  have hγinv : 0 < γ⁻¹ := inv_pos.2 hγ
  have hx0 : 0 ≤ x := by linarith
  refine ⟨⌊x / l⌋₊, ?_, ?_⟩
  · have hlt := Nat.lt_floor_add_one (x / l)
    rw [div_lt_iff₀ hl] at hlt
    linarith
  · have hle := Nat.floor_le (div_nonneg hx0 hl.le)
    rwa [le_div_iff₀ hl] at hle

/-- **Good numbers in proportion.** Let each cube whose side `h = j * l ≥ 1 / γ` is a multiple of
`l ≤ 1 / γ` have a number `k ∈ [c₅ * h ^ d, C₅ * h ^ d]` with `s k ≤ C₇ * h ^ (d - 1) / γ`.
Then each `n ≥ 2 ^ d * C₅ * γ ^ (-d)` has such a number in `[a * n, n]`, `a = c₅ / (2 ^ d * C₅)`. -/
theorem good_of_multiples {d : ℕ} (hd : 2 ≤ d) {c₅ C₅ C₇ γ l : ℝ} {s : ℕ → ℝ}
    (hc₅ : 0 < c₅) (hC₅ : 0 < C₅) (hC₇ : 0 < C₇) (hγ : 0 < γ) (hl : 0 < l) (hlγ : l ≤ γ⁻¹)
    (hgood : ∀ j : ℕ, γ⁻¹ ≤ j * l → ∃ k : ℕ,
      c₅ * (j * l) ^ d ≤ k ∧ (k : ℝ) ≤ C₅ * (j * l) ^ d ∧ s k ≤ C₇ * ((j * l) ^ (d - 1) / γ))
    (n : ℕ) (hn : 2 ^ d * C₅ * (γ ^ d)⁻¹ ≤ n) :
    ∃ k : ℕ, c₅ / (2 ^ d * C₅) * n ≤ k ∧ k ≤ n ∧
      s k ≤ C₇ / C₅ ^ (((d : ℝ) - 1) / d) * ((n : ℝ) ^ (((d : ℝ) - 1) / d) / γ) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hdr : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hquot : 0 ≤ (n : ℝ) / C₅ := div_nonneg hn0 hC₅.le
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((n : ℝ) / C₅) ^ ((d : ℝ)⁻¹) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := hx ▸ Real.rpow_nonneg hquot _
  have hxd : x ^ d = n / C₅ := hx ▸ root_pow hd hquot
  have hxd1 : x ^ (d - 1) = ((n : ℝ) / C₅) ^ (((d : ℝ) - 1) / d) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hquot, Nat.cast_sub (by omega), Nat.cast_one]
    congr 1
    field_simp
  have hxlarge : 2 * γ⁻¹ ≤ x := by
    rw [← pow_le_pow_iff_left₀ (by positivity) hx0 (by omega : d ≠ 0), hxd, le_div_iff₀ hC₅,
      mul_pow, inv_pow]
    linarith
  obtain ⟨j, hjlow, hjup⟩ := exists_multiple hγ hl hlγ hxlarge
  have hj0 : (0 : ℝ) ≤ j * l := by positivity
  obtain ⟨k, hklow, hkup, hk⟩ := hgood j (by linarith)
  refine ⟨k, ?_, ?_, ?_⟩
  · calc c₅ / (2 ^ d * C₅) * n = c₅ * (x / 2) ^ d := by rw [div_pow, hxd]; field_simp
      _ ≤ c₅ * (j * l) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hjlow d) hc₅.le
      _ ≤ k := hklow
  · have hkr : (k : ℝ) ≤ n := by
      calc (k : ℝ) ≤ C₅ * (j * l) ^ d := hkup
        _ ≤ C₅ * x ^ d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hj0 hjup d) hC₅.le
        _ = n := by rw [hxd]; field_simp
    exact_mod_cast hkr
  · calc s k ≤ C₇ * ((j * l) ^ (d - 1) / γ) := hk
      _ ≤ C₇ * (x ^ (d - 1) / γ) := by
        refine mul_le_mul_of_nonneg_left ?_ hC₇.le
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hj0 hjup _) hγ.le
      _ = _ := by rw [hxd1, Real.div_rpow hn0 hC₅.le]; ring

/-- **The upper bound of the theorem** from the good numbers of the cubes. The constant depends only
on `d, A, c₅, C₅, C₇`. -/
theorem upper_bound_of_multiples {d : ℕ} (hd : 2 ≤ d) {A c₅ C₅ C₇ : ℝ} (hA : 0 < A)
    (hc₅ : 0 < c₅) (hC₅ : 0 < C₅) (hC₇ : 0 < C₇) :
    ∃ C : ℝ, 0 < C ∧ ∀ (γ l : ℝ) (s : ℕ → ℝ), 0 < γ → 0 < l → l ≤ γ⁻¹ → Subadditive s →
      (∀ n : ℕ, s n ≤ A * n) →
      (∀ j : ℕ, γ⁻¹ ≤ j * l → ∃ k : ℕ, c₅ * (j * l) ^ d ≤ k ∧ (k : ℝ) ≤ C₅ * (j * l) ^ d ∧
        s k ≤ C₇ * ((j * l) ^ (d - 1) / γ)) →
      ∀ n : ℕ, s n ≤ C * min (n : ℝ) ((n : ℝ) ^ (((d : ℝ) - 1) / d) / γ) := by
  -- the smaller one of `c₅` and `C₅`, so that the proportion is at most `1`
  have hm : 0 < min c₅ C₅ := lt_min hc₅ hC₅
  have hden : 0 < 2 ^ d * C₅ := by positivity
  have hprop : min c₅ C₅ / (2 ^ d * C₅) ≤ 1 := by
    rw [div_le_one hden]
    have htwo : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    calc min c₅ C₅ ≤ 1 * C₅ := by rw [one_mul]; exact min_le_right _ _
      _ ≤ 2 ^ d * C₅ := mul_le_mul_of_nonneg_right htwo hC₅.le
  obtain ⟨C, hC, hall⟩ := all_numbers hd (div_pos hm hden) hprop hA
    (div_pos hC₇ (Real.rpow_pos_of_pos hC₅ (((d : ℝ) - 1) / d))) hden
  refine ⟨C, hC, fun γ l s hγ hl hlγ hsub hlin hgood => hall γ s hγ hsub hlin ?_⟩
  refine good_of_multiples hd hm hC₅ hC₇ hγ hl hlγ fun j hj => ?_
  obtain ⟨k, hklow, hkup, hk⟩ := hgood j hj
  refine ⟨k, le_trans ?_ hklow, hkup, hk⟩
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)

/-! ### Both steps together -/

/-- If one particle has no energy, no cluster has a positive energy. -/
lemma energy_nonpos {E : ℕ → ℝ} (hsub : Subadditive E) (hE0 : E 0 = 0) (hE1 : E 1 ≤ 0) (n : ℕ) :
    E n ≤ 0 := by
  induction n with
  | zero => exact hE0.le
  | succ n ih => exact (hsub n 1).trans (by linarith)

/-- **Volume and surface energy**, all the arithmetic. The input from quantum mechanics is: `E` is
subadditive with `E 0 = 0` and `E 1 ≤ 0`, `|μ| ≤ A`, the lower bound, and the good numbers of the
cubes. The result is the theorem of the paper with one constant `C`, uniform in `γ`, without the
statement on the eigenvalue. -/
theorem volume_and_surface {d : ℕ} (hd : 2 ≤ d) {A c c₅ C₅ C₇ : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hc₅ : 0 < c₅) (hC₅ : 0 < C₅) (hC₇ : 0 < C₇) :
    ∃ C : ℝ, 0 < C ∧ ∀ (γ l μ : ℝ) (E : ℕ → ℝ), 0 < γ → γ ≤ 1 → 0 < l → l ≤ γ⁻¹ → |μ| ≤ A →
      Subadditive E → E 0 = 0 → E 1 ≤ 0 →
      (∀ N : ℕ, 1 ≤ N →
        c * min (N : ℝ) ((N : ℝ) ^ (((d : ℝ) - 1) / d) / γ) ≤ E N - μ * N) →
      (∀ j : ℕ, γ⁻¹ ≤ j * l → ∃ k : ℕ, c₅ * (j * l) ^ d ≤ k ∧ (k : ℝ) ≤ C₅ * (j * l) ^ d ∧
        E k - μ * k ≤ C₇ * ((j * l) ^ (d - 1) / γ)) →
      (∀ N : ℕ, 1 ≤ N →
        c * min (N : ℝ) ((N : ℝ) ^ (((d : ℝ) - 1) / d) / γ) ≤ E N - μ * N ∧
        E N - μ * N ≤ C * min (N : ℝ) ((N : ℝ) ^ (((d : ℝ) - 1) / d) / γ)) ∧
      ∀ N₀ : ℝ, (γ ^ d)⁻¹ ≤ N₀ → ∃ N : ℕ, N₀ < N ∧ (N : ℝ) ≤ C * N₀ ∧
        ∀ k : ℕ, 0 < k → k < N → E N < E k + E (N - k) := by
  obtain ⟨C₁, hC₁, hupper⟩ := upper_bound_of_multiples hd hA hc₅ hC₅ hC₇
  obtain ⟨C₂, -, hstrict⟩ := exists_uniform_strict_split hd hc hC₁
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, ?_⟩
  intro γ l μ E hγ hγ1 hl hlγ hμ hsub hE0 hE1 hlower hgood
  have hbound := hupper γ l (fun n => E n - μ * n) hγ hl hlγ
    (fun m n => by
      have hadd := hsub m n
      push_cast
      linarith)
    (fun n => by
      have hEn := energy_nonpos hsub hE0 hE1 n
      have hμn : -μ * n ≤ A * n :=
        mul_le_mul_of_nonneg_right ((neg_le_abs μ).trans hμ) (Nat.cast_nonneg n)
      linarith)
    hgood
  have hboth : ∀ N : ℕ, 1 ≤ N →
      c * min (N : ℝ) ((N : ℝ) ^ (((d : ℝ) - 1) / d) / γ) ≤ E N - μ * N ∧
      E N - μ * N ≤ C₁ * min (N : ℝ) ((N : ℝ) ^ (((d : ℝ) - 1) / d) / γ) :=
    fun N hN => ⟨hlower N hN, hbound N⟩
  refine ⟨fun N hN => ⟨hlower N hN, (hbound N).trans ?_⟩, fun N₀ hN₀ => ?_⟩
  · refine mul_le_mul_of_nonneg_right (le_max_left _ _) ?_
    exact le_min (Nat.cast_nonneg N) (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) hγ.le)
  · have hN₀pos : 0 ≤ N₀ := le_trans (by positivity) hN₀
    obtain ⟨N, hNlow, hNup, hN⟩ := hstrict γ μ E hγ hγ1 hboth N₀ hN₀
    exact ⟨N, hNlow, hNup.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hN₀pos), hN⟩

end QuantumVDW.Surface
