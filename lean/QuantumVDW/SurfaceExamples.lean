module

-- QuantumVDW/SurfaceExamples.lean : tests of QuantumVDW.Surface.
-- version 0.10 — 20261226 : a model for all assumptions, and a counterexample.

public import QuantumVDW.Surface

/-!
# Tests

The model energy `E n = -n + min n (n ^ ((d-1)/d) / γ)` with `μ = -1` satisfies all assumptions of
`volume_and_surface`, for all `0 < γ ≤ 1` with the same constants. So the theorem is not empty.
The energy `E n = 0` has no strict number, so the lower bound cannot be left out.
-/

@[expose] public section

namespace QuantumVDW.Surface.Examples

/-- The surface energy of the model. -/
noncomputable def drop (d : ℕ) (γ : ℝ) (n : ℕ) : ℝ :=
  min (n : ℝ) ((n : ℝ) ^ (((d : ℝ) - 1) / d) / γ)

lemma drop_zero {d : ℕ} (hd : 2 ≤ d) (γ : ℝ) : drop d γ 0 = 0 := by
  simp [drop, Real.zero_rpow (exponent_pos hd).ne']

lemma drop_one (d : ℕ) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) : drop d γ 1 = 1 := by
  have hinv : 1 ≤ 1 / γ := (one_le_div hγ).2 hγ1
  simp only [drop, Nat.cast_one, Real.one_rpow]
  exact min_eq_left hinv

/-- The surface energy per particle decreases. -/
lemma drop_mul_le {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) {m n : ℕ} (hmn : m ≤ n) :
    drop d γ n * m ≤ drop d γ m * n := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmnr : (m : ℝ) ≤ n := by exact_mod_cast hmn
  rw [drop, drop, min_mul_of_nonneg _ _ hn0]
  refine le_min ?_ ?_
  · calc _ ≤ (n : ℝ) * m := mul_le_mul_of_nonneg_right (min_le_left _ _) hm0
      _ = m * n := mul_comm _ _
  · have hroot : (m : ℝ) ^ ((d : ℝ)⁻¹) ≤ (n : ℝ) ^ ((d : ℝ)⁻¹) :=
      Real.rpow_le_rpow hm0 hmnr (by positivity)
    have hfac : 0 ≤ (n : ℝ) ^ (((d : ℝ) - 1) / d) * (m : ℝ) ^ (((d : ℝ) - 1) / d) / γ := by
      positivity
    calc _ ≤ (n : ℝ) ^ (((d : ℝ) - 1) / d) / γ * m :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hm0
      _ = (n : ℝ) ^ (((d : ℝ) - 1) / d) / γ *
          ((m : ℝ) ^ (((d : ℝ) - 1) / d) * (m : ℝ) ^ ((d : ℝ)⁻¹)) := by rw [rpow_mul_root hd hm0]
      _ = (n : ℝ) ^ (((d : ℝ) - 1) / d) * (m : ℝ) ^ (((d : ℝ) - 1) / d) / γ *
          (m : ℝ) ^ ((d : ℝ)⁻¹) := by ring
      _ ≤ (n : ℝ) ^ (((d : ℝ) - 1) / d) * (m : ℝ) ^ (((d : ℝ) - 1) / d) / γ *
          (n : ℝ) ^ ((d : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hroot hfac
      _ = (m : ℝ) ^ (((d : ℝ) - 1) / d) / γ *
          ((n : ℝ) ^ (((d : ℝ) - 1) / d) * (n : ℝ) ^ ((d : ℝ)⁻¹)) := by ring
      _ = _ := by rw [rpow_mul_root hd hn0]

lemma drop_subadditive {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) : Subadditive (drop d γ) := by
  intro m n
  rcases Nat.eq_zero_or_pos (m + n) with hzero | hpos
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    simp [drop_zero hd]
  · have hposr : (0 : ℝ) < m + n := by exact_mod_cast hpos
    have hfirst := drop_mul_le hd hγ (Nat.le_add_right m n)
    have hsecond := drop_mul_le hd hγ (Nat.le_add_left n m)
    push_cast at hfirst hsecond
    refine le_of_mul_le_mul_right ?_ hposr
    linarith

/-- The good numbers of the model: `k = ⌈h ^ d⌉` for the side `h ≥ 1 / γ`. -/
lemma drop_good {d : ℕ} (hd : 2 ≤ d) {γ h : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hh : γ⁻¹ ≤ h) :
    ∃ k : ℕ, 1 * h ^ d ≤ k ∧ (k : ℝ) ≤ 2 * h ^ d ∧ drop d γ k ≤ 2 * (h ^ (d - 1) / γ) := by
  have hh1 : 1 ≤ h := ((one_le_inv₀ hγ).2 hγ1).trans hh
  have hh0 : 0 ≤ h := by linarith
  have hhd : 1 ≤ h ^ d := one_le_pow₀ hh1
  have hdr : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hθ1 : ((d : ℝ) - 1) / d ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hup : (⌈h ^ d⌉₊ : ℝ) ≤ 2 * h ^ d := by
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ h ^ d)
    linarith
  refine ⟨⌈h ^ d⌉₊, by rw [one_mul]; exact Nat.le_ceil _, hup, ?_⟩
  have hpow : (h ^ d) ^ (((d : ℝ) - 1) / d) = h ^ (d - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh0, ← Real.rpow_natCast, Nat.cast_sub (by omega),
      Nat.cast_one]
    congr 1
    field_simp
  have htwo : (2 : ℝ) ^ (((d : ℝ) - 1) / d) ≤ 2 := by
    calc (2 : ℝ) ^ (((d : ℝ) - 1) / d) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1
      _ = 2 := Real.rpow_one 2
  calc drop d γ ⌈h ^ d⌉₊ ≤ (⌈h ^ d⌉₊ : ℝ) ^ (((d : ℝ) - 1) / d) / γ := min_le_right _ _
    _ ≤ (2 * h ^ d) ^ (((d : ℝ) - 1) / d) / γ :=
      div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hup (exponent_pos hd).le) hγ.le
    _ = 2 ^ (((d : ℝ) - 1) / d) * (h ^ (d - 1) / γ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), hpow, mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right htwo (by positivity)

/-- **The assumptions of `volume_and_surface` hold together**, for all `γ` with the same constants:
the model `E n = -n + drop n` with `μ = -1`, `l = 1 / γ`. -/
theorem model_theorem {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ N₀ : ℝ, (γ ^ d)⁻¹ ≤ N₀ →
      ∃ N : ℕ, N₀ < N ∧ (N : ℝ) ≤ C * N₀ ∧ ∀ k : ℕ, 0 < k → k < N →
        -(N : ℝ) + drop d γ N < (-(k : ℝ) + drop d γ k) + (-((N - k : ℕ) : ℝ) + drop d γ (N - k)) := by
  obtain ⟨C, hC, hmain⟩ := volume_and_surface hd (A := 1) (c := 1) (c₅ := 1) (C₅ := 2) (C₇ := 2)
    one_pos one_pos one_pos two_pos two_pos
  refine ⟨C, hC, fun γ hγ hγ1 => ?_⟩
  refine (hmain γ γ⁻¹ (-1) (fun n => -(n : ℝ) + drop d γ n) hγ hγ1 (inv_pos.2 hγ) le_rfl
    (by norm_num) ?_ ?_ ?_ ?_ ?_).2
  · intro m n
    have hadd := drop_subadditive hd hγ m n
    push_cast
    linarith
  · simp [drop_zero hd]
  · simp [drop_one d hγ hγ1]
  · intro N _
    simp [drop]
  · intro j hj
    obtain ⟨k, hklow, hkup, hk⟩ := drop_good hd hγ hγ1 hj
    exact ⟨k, hklow, hkup, by linarith⟩

/-- The strict step alone for the model: here `C' = 2`, so there is a strict number in
`(N₀, 2 * N₀]`. -/
example {d : ℕ} (hd : 2 ≤ d) {γ N₀ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hN₀ : (γ ^ d)⁻¹ ≤ N₀) :
    ∃ N : ℕ, N₀ < N ∧ (N : ℝ) ≤ 2 * N₀ ∧
      ∀ k : ℕ, 0 < k → k < N → drop d γ N < drop d γ k + drop d γ (N - k) := by
  have hstrict := exists_strict_split hd (c := 1) (C := 1) (μ := 0) (E := drop d γ) hγ hγ1 one_pos
    (fun N _ => by simp [drop]) hN₀
  norm_num at hstrict
  exact hstrict

/-- Numbers: `d = 3`, `γ = 1 / 10`, `N₀ = 1000`. -/
example : ∃ N : ℕ, (1000 : ℝ) < N ∧ (N : ℝ) ≤ 2 * 1000 ∧ ∀ k : ℕ, 0 < k → k < N →
    drop 3 (1 / 10) N < drop 3 (1 / 10) k + drop 3 (1 / 10) (N - k) := by
  have hstrict := exists_strict_split (d := 3) (by norm_num) (γ := 1 / 10) (N₀ := 1000) (c := 1)
    (C := 1) (μ := 0) (E := drop 3 (1 / 10)) (by norm_num) (by norm_num) one_pos
    (fun N _ => by simp [drop]) (by norm_num)
  norm_num at hstrict ⊢
  exact hstrict

/-- Without the lower bound the strict step is false: `E = 0` has no strict number above `1`. -/
example : ¬ ∃ N : ℕ, 1 < N ∧ ∀ k : ℕ, 0 < k → k < N →
    (fun _ : ℕ => (0 : ℝ)) N < (fun _ : ℕ => (0 : ℝ)) k + (fun _ : ℕ => (0 : ℝ)) (N - k) := by
  rintro ⟨N, hN, hstrict⟩
  simpa using hstrict 1 one_pos hN

end QuantumVDW.Surface.Examples
