module

public import QuantumVDW.TorusSplitFinal
public import QuantumVDW.TorusEntropy
public import QuantumVDW.PressureLimit
public import QuantumVDW.OccupationProof

/-!
# Proposition 6.1 (Forbidden Slopes) on Any `TorMeasuredSystem`
## version 0.10 — 20261226. Combines `tor_splitting` (Prop. 5.1), `tor_gluing` (Prop. 5.2), `tor_hidden_card_le`, `false_label_prob_le`, `partition_isoperimetry`, and `near_optimal_canonical` to prove `ForbiddenSlopes g.reference g.p` unconditionally from any uniform `TorMeasuredSystem` provider.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section

namespace QuantumVDW.TwoPhase
open Torus Glue Corridor Kac GridCut Packing Walls Measurement Truncate _root_.QuantumVDW.Localization

variable {d ν n : ℕ}

/-! ## Step 1: Elementary exponential-sum bounds -/

lemma geom_sum_Icc_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m₀ M : ℕ) :
    ∑ k ∈ Finset.Icc m₀ M, r ^ k ≤ r ^ m₀ / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [le_div_iff₀ h1r]
  by_cases hle : m₀ ≤ M
  · have hshift : ∑ k ∈ Finset.Icc m₀ M, r ^ k =
        r ^ m₀ * ∑ j ∈ Finset.range (M - m₀ + 1), r ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - m₀)
        (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun k₁ hk₁ k₂ hk₂ heq => by
          have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
        (fun j hj => ⟨m₀ + j, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
        (fun k hk => by
          have := Finset.mem_Icc.mp hk
          rw [← pow_add, show m₀ + (k - m₀) = k by omega])
    rw [hshift, mul_assoc, mul_comm _ (1 - r), ← mul_assoc]
    have hgeom : (∑ j ∈ Finset.range (M - m₀ + 1), r ^ j) * (1 - r) = 1 - r ^ (M - m₀ + 1) := by
      have h := geom_sum_mul r (M - m₀ + 1)
      have h' : (∑ j ∈ Finset.range (M - m₀ + 1), r ^ j) * (1 - r) =
          -((∑ j ∈ Finset.range (M - m₀ + 1), r ^ j) * (r - 1)) := by ring
      rw [h', h]; ring
    have hmul : r ^ m₀ * ((∑ j ∈ Finset.range (M - m₀ + 1), r ^ j) * (1 - r)) ≤ r ^ m₀ * 1 :=
      mul_le_mul_of_nonneg_left (by rw [hgeom]; linarith [pow_nonneg hr0 (M - m₀ + 1)]) (pow_nonneg hr0 m₀)
    linarith
  · have hemp : Finset.Icc m₀ M = ∅ := Finset.Icc_eq_empty hle
    rw [hemp, Finset.sum_empty, zero_mul]
    exact pow_nonneg hr0 m₀

lemma hidden_exp_sum_le (d : ℕ) {a : ℝ} (ha : (d : ℝ) + (d : ℝ) * Real.log 5 + 2 ≤ a) (N : ℕ) :
    ∑ m ∈ Finset.Icc 2 N, ((2 * m + 1 : ℕ) : ℝ) ^ d * Real.exp (-a * ((m - 1 : ℕ) : ℝ)) ≤
      2 * (5 : ℝ) ^ d * Real.exp ((d : ℝ) - a) := by
  let r : ℝ := (5 : ℝ) ^ d * Real.exp ((d : ℝ) - a)
  have hr0 : 0 ≤ r := by unfold r; positivity
  have hr_half : r ≤ 1 / 2 := by
    unfold r
    have h5 : (5 : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log 5) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 5)]
    rw [h5, ← Real.exp_add]
    have hle : (d : ℝ) * Real.log 5 + ((d : ℝ) - a) ≤ -2 := by linarith
    have hexp : Real.exp ((d : ℝ) * Real.log 5 + ((d : ℝ) - a)) ≤ Real.exp (-2) := Real.exp_le_exp.mpr hle
    have h2 : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num : (0 : ℝ) < 1 / 2)]
      have := Real.add_one_le_exp (2 : ℝ); linarith
    exact hexp.trans h2
  have hterm (m : ℕ) (hm : m ∈ Finset.Icc 2 N) :
      ((2 * m + 1 : ℕ) : ℝ) ^ d * Real.exp (-a * ((m - 1 : ℕ) : ℝ)) ≤ r ^ (m - 1) := by
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have h1 : ((2 * m + 1 : ℕ) : ℝ) ≤ 5 * ((m - 1 : ℕ) : ℝ) := by
      have : 2 * m + 1 ≤ 5 * (m - 1) := by omega
      exact_mod_cast this
    have h2 : ((m - 1 : ℕ) : ℝ) ^ d ≤ Real.exp ((d : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
      calc ((m - 1 : ℕ) : ℝ) ^ d ≤ (Real.exp ((m - 1 : ℕ) : ℝ)) ^ d :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp ((m - 1 : ℕ) : ℝ)]) d
        _ = Real.exp ((d : ℝ) * ((m - 1 : ℕ) : ℝ)) := (Real.exp_natCast_mul d ((m - 1 : ℕ) : ℝ)).symm
    have h5_pow : (5 : ℝ) ^ d ≤ ((5 : ℝ) ^ d) ^ (m - 1) := by
      have hge1 : (1 : ℝ) ≤ (5 : ℝ) ^ d := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 5)
      calc (5 : ℝ) ^ d = ((5 : ℝ) ^ d) ^ 1 := (pow_one _).symm
        _ ≤ ((5 : ℝ) ^ d) ^ (m - 1) := pow_le_pow_right₀ hge1 (by omega)
    calc ((2 * m + 1 : ℕ) : ℝ) ^ d * Real.exp (-a * ((m - 1 : ℕ) : ℝ))
        ≤ (5 * ((m - 1 : ℕ) : ℝ)) ^ d * Real.exp (-a * ((m - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 d) (Real.exp_pos _).le
      _ = (5 : ℝ) ^ d * (((m - 1 : ℕ) : ℝ) ^ d * Real.exp (-a * ((m - 1 : ℕ) : ℝ))) := by rw [mul_pow]; ring
      _ ≤ ((5 : ℝ) ^ d) ^ (m - 1) * (Real.exp ((d : ℝ) * ((m - 1 : ℕ) : ℝ)) * Real.exp (-a * ((m - 1 : ℕ) : ℝ))) :=
          mul_le_mul h5_pow (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) (by positivity) (by positivity)
      _ = ((5 : ℝ) ^ d) ^ (m - 1) * Real.exp (((d : ℝ) - a) * ((m - 1 : ℕ) : ℝ)) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = r ^ (m - 1) := by
          unfold r; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  calc ∑ m ∈ Finset.Icc 2 N, ((2 * m + 1 : ℕ) : ℝ) ^ d * Real.exp (-a * ((m - 1 : ℕ) : ℝ))
      ≤ ∑ m ∈ Finset.Icc 2 N, r ^ (m - 1) := Finset.sum_le_sum hterm
    _ = ∑ k ∈ Finset.Icc 1 (N - 1), r ^ k := by
        refine Finset.sum_bij (fun m _ => m - 1)
          (fun m hm => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hm; omega))
          (fun m₁ hm₁ m₂ hm₂ heq => by have := Finset.mem_Icc.mp hm₁; have := Finset.mem_Icc.mp hm₂; omega)
          (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega), by omega⟩)
          (fun _ _ => rfl)
    _ ≤ r ^ 1 / (1 - r) := geom_sum_Icc_le hr0 (by linarith) 1 (N - 1)
    _ ≤ r / (1 / 2) := by
        rw [pow_one]; exact div_le_div_of_nonneg_left hr0 (by norm_num) (by linarith)
    _ = 2 * (5 : ℝ) ^ d * Real.exp ((d : ℝ) - a) := by unfold r; ring

lemma entropy_tail_le (d : ℕ) {C_k : ℝ} (hCk : 4 * ((d : ℝ) * Real.log 9 + Real.log 8) ≤ C_k)
    (N M : ℕ) :
    ∑ k ∈ Finset.Icc (N + 1) M, ((9 : ℝ) ^ d) ^ k * (1 + C_k * (k : ℝ)) * Real.exp (-C_k * (k : ℝ)) ≤
      Real.exp (-(C_k / 2) * (N : ℝ)) := by
  have hCk_nn : 0 ≤ C_k := by
    have : 0 ≤ (d : ℝ) * Real.log 9 + Real.log 8 :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num))) (Real.log_nonneg (by norm_num))
    linarith
  let r : ℝ := (1 / 8 : ℝ) * Real.exp (-(C_k / 2))
  have hr0 : 0 ≤ r := by unfold r; positivity
  have hr1 : r ≤ 1 / 8 := by
    unfold r
    have h1 : Real.exp (-(C_k / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hterm (k : ℕ) :
      ((9 : ℝ) ^ d) ^ k * (1 + C_k * (k : ℝ)) * Real.exp (-C_k * (k : ℝ)) ≤ 4 * r ^ k := by
    have h1 : 1 + C_k * (k : ℝ) ≤ 4 * Real.exp ((C_k / 4) * (k : ℝ)) := by
      have hex := Real.add_one_le_exp ((C_k / 4) * (k : ℝ))
      linarith
    have hbase : (9 : ℝ) ^ d * Real.exp (-(3 * C_k / 4)) ≤ r := by
      unfold r
      have h9 : (9 : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log 9) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 9)]
      have h8 : (1 / 8 : ℝ) = Real.exp (-Real.log 8) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8), one_div]
      rw [h9, h8, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc ((9 : ℝ) ^ d) ^ k * (1 + C_k * (k : ℝ)) * Real.exp (-C_k * (k : ℝ))
        ≤ ((9 : ℝ) ^ d) ^ k * (4 * Real.exp ((C_k / 4) * (k : ℝ))) * Real.exp (-C_k * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (Real.exp_pos _).le
      _ = 4 * (((9 : ℝ) ^ d) ^ k * Real.exp (-(3 * C_k / 4) * (k : ℝ))) := by
          have hexp : Real.exp ((C_k / 4) * (k : ℝ)) * Real.exp (-C_k * (k : ℝ)) =
              Real.exp (-(3 * C_k / 4) * (k : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [mul_assoc _ (4 * _), mul_assoc 4, hexp]; ring
      _ = 4 * ((9 : ℝ) ^ d * Real.exp (-(3 * C_k / 4))) ^ k := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 3; ring
      _ ≤ 4 * r ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase k) (by norm_num)
  calc ∑ k ∈ Finset.Icc (N + 1) M, ((9 : ℝ) ^ d) ^ k * (1 + C_k * (k : ℝ)) * Real.exp (-C_k * (k : ℝ))
      ≤ ∑ k ∈ Finset.Icc (N + 1) M, 4 * r ^ k := Finset.sum_le_sum fun k _ => hterm k
    _ = 4 * ∑ k ∈ Finset.Icc (N + 1) M, r ^ k := (Finset.mul_sum ..).symm
    _ ≤ 4 * (r ^ (N + 1) / (1 - r)) := mul_le_mul_of_nonneg_left (geom_sum_Icc_le hr0 (by linarith) (N + 1) M) (by norm_num)
    _ ≤ 4 * (r ^ (N + 1) / (7 / 8)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (pow_nonneg hr0 _) (by norm_num) (by linarith)) (by norm_num)
    _ = (32 / 7) * (r * r ^ N) := by rw [pow_succ']; ring
    _ ≤ (32 / 7) * ((1 / 8) * (Real.exp (-(C_k / 2))) ^ N) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hr1 ?_ (pow_nonneg hr0 N) (by norm_num)) (by norm_num)
        refine pow_le_pow_left₀ hr0 ?_ N
        unfold r; linarith [Real.exp_pos (-(C_k / 2))]
    _ ≤ 1 * (Real.exp (-(C_k / 2))) ^ N := by nlinarith [pow_nonneg (Real.exp_pos (-(C_k / 2))).le N]
    _ = Real.exp (-(C_k / 2) * (N : ℝ)) := by rw [one_mul, ← Real.exp_nat_mul]; congr 1; ring

lemma false_tail_le (d R_w : ℕ) {η B κhd : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hκ : 0 ≤ κhd)
    (hB : (d : ℝ) * Real.log 9 + (d : ℝ) * Real.log ((2 * R_w + 1 : ℕ) : ℝ) + 1 +
      (((2 * R_w + 1) ^ d : ℕ) : ℝ) * Real.log 2 + Real.log (4 / η) + κhd / 2 ≤ η * B / 4)
    (N M : ℕ) :
    ∑ k ∈ Finset.Icc (N + 1) M,
      ((9 : ℝ) ^ d) ^ k * (((2 * R_w + 1 : ℕ) : ℝ) ^ d * (k : ℝ)) *
        ((2 : ℝ) ^ ((2 * R_w + 1) ^ d)) ^ k * Real.exp (-(η * B / 4) * (k : ℝ)) ≤
      (η / 2) * Real.exp (-(κhd / 2) * (N : ℝ)) := by
  let r : ℝ := (η / 4) * Real.exp (-(κhd / 2))
  have hr0 : 0 ≤ r := by unfold r; positivity
  have hr_le : r ≤ 1 / 4 := by
    unfold r
    have h1 : Real.exp (-(κhd / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc (N + 1) M) :
      ((9 : ℝ) ^ d) ^ k * (((2 * R_w + 1 : ℕ) : ℝ) ^ d * (k : ℝ)) *
        ((2 : ℝ) ^ ((2 * R_w + 1) ^ d)) ^ k * Real.exp (-(η * B / 4) * (k : ℝ)) ≤ r ^ k := by
    have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hR1 : (1 : ℝ) ≤ ((2 * R_w + 1 : ℕ) : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast (show 1 ≤ 2 * R_w + 1 by omega))
    have hR_pow : ((2 * R_w + 1 : ℕ) : ℝ) ^ d ≤ (((2 * R_w + 1 : ℕ) : ℝ) ^ d) ^ k :=
      (pow_one _).symm.trans_le (pow_le_pow_right₀ hR1 hk1)
    have hk_exp : (k : ℝ) ≤ (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]; linarith [Real.add_one_le_exp (k : ℝ)]
    have hbase : (9 : ℝ) ^ d * ((2 * R_w + 1 : ℕ) : ℝ) ^ d * Real.exp 1 *
        (2 : ℝ) ^ ((2 * R_w + 1) ^ d) * Real.exp (-(η * B / 4)) ≤ r := by
      unfold r
      have h9 : (9 : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log 9) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 9)]
      have hR : ((2 * R_w + 1 : ℕ) : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log ((2 * R_w + 1 : ℕ) : ℝ)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
      have h2 : (2 : ℝ) ^ ((2 * R_w + 1) ^ d) = Real.exp ((((2 * R_w + 1) ^ d : ℕ) : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      have hη4 : η / 4 = Real.exp (-Real.log (4 / η)) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      rw [h9, hR, h2, hη4]
      simp only [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc ((9 : ℝ) ^ d) ^ k * (((2 * R_w + 1 : ℕ) : ℝ) ^ d * (k : ℝ)) *
          ((2 : ℝ) ^ ((2 * R_w + 1) ^ d)) ^ k * Real.exp (-(η * B / 4) * (k : ℝ))
        ≤ ((9 : ℝ) ^ d) ^ k * ((((2 * R_w + 1 : ℕ) : ℝ) ^ d) ^ k * (Real.exp 1) ^ k) *
          ((2 : ℝ) ^ ((2 * R_w + 1) ^ d)) ^ k * Real.exp (-(η * B / 4) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul hR_pow hk_exp (Nat.cast_nonneg k) (by positivity)) (by positivity))
            (by positivity)) (Real.exp_pos _).le
      _ = ((9 : ℝ) ^ d * ((2 * R_w + 1 : ℕ) : ℝ) ^ d * Real.exp 1 *
            (2 : ℝ) ^ ((2 * R_w + 1) ^ d) * Real.exp (-(η * B / 4))) ^ k := by
          simp only [mul_pow, ← Real.exp_nat_mul]
          have hmul_exp : Real.exp (-(η * B / 4) * (k : ℝ)) = Real.exp ((k : ℝ) * -(η * B / 4)) := by
            congr 1; ring
          rw [hmul_exp]; ring
      _ ≤ r ^ k := pow_le_pow_left₀ (by positivity) hbase k
  calc ∑ k ∈ Finset.Icc (N + 1) M, _ ≤ ∑ k ∈ Finset.Icc (N + 1) M, r ^ k := Finset.sum_le_sum hterm
    _ ≤ r ^ (N + 1) / (1 - r) := geom_sum_Icc_le hr0 (by linarith) (N + 1) M
    _ ≤ r ^ (N + 1) / (3 / 4) := div_le_div_of_nonneg_left (pow_nonneg hr0 _) (by norm_num) (by linarith)
    _ = (4 / 3) * (r * r ^ N) := by rw [pow_succ']; ring
    _ ≤ (4 / 3) * ((η / 4) * (Real.exp (-(κhd / 2))) ^ N) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (pow_nonneg hr0 N) (by positivity)) (by norm_num)
        · unfold r; have h1 : Real.exp (-(κhd / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith); nlinarith
        · refine pow_le_pow_left₀ hr0 ?_ N
          unfold r; exact mul_le_of_le_one_left (Real.exp_pos _).le (by linarith)
    _ ≤ (η / 2) * (Real.exp (-(κhd / 2))) ^ N := by nlinarith [pow_nonneg (Real.exp_pos (-(κhd / 2))).le N]
    _ = (η / 2) * Real.exp (-(κhd / 2) * (N : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; congr 1; ring

/-! ## Step 2: Trivial 1-outcome payment bound, phase variance bound, and Markov + isoperimetry -/

/-- Applying `payoff_partition_lower` to the trivial 1-outcome measurement `P = ⟨univ, ∅, ∅⟩`
bounds the total expected `torPay` over all blocks by `ε_W * ν^d`. -/
lemma total_pay_bound {g : Gas d} {β γ h x C_cor α μ l r τ s c C_blk Lc R_sm B ζ : ℝ}
    {ψ : ℝ → ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hh : g.r + 5 ≤ h) (h1 : γ * h ≤ 1)
    [NeZero ν] (hν : 2 * (⌈1 / (γ * h)⌉₊ + 4) < ν)
    (u : Canonical g (cube d ((ν : ℝ) * h)) n)
    (hQ1 : ∀ z : Unit, Outcome (fun _ : Position d n => (1 : ℝ)) 0)
    (sys1 : TorMeasuredSystem g β γ h x 0 u (fun _ _ => (1 : ℝ)) le_rfl hQ1 C_cor)
    (hsb : ∀ z : Unit, 0 < measProb u (fun _ _ => (1 : ℝ)) z → ∀ b : Block d ν,
      -pv g.reference α μ * h ^ d +
        c * h ^ d * measMean u (fun _ _ => (1 : ℝ)) z (fun y => min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) -
        (C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h) * h ^ d ≤
      measKin u le_rfl hQ1 z b + measPhi u (fun _ _ => (1 : ℝ)) z b / 2 - g.T * sys1.S z {b} -
        x * measNum u (fun _ _ => (1 : ℝ)) z b -
        (β / 2) * h ^ d * measMean u (fun _ _ => (1 : ℝ)) z (fun y => (torDensity h b y) ^ 2)) :
      let ε_pair : ℝ := (3 : ℝ) ^ d * phiInterC g / h + 2 * β * (((d : ℝ) + 3) ^ d) ^ 2 * Glue.oscillation g (γ * h)
      labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
        (fun y _ => ∑ b : Block d ν, torPay g β γ h l r c (fun a => torDensity h a y) b) ≤
      (pv g.reference α μ - wrapPressure g β γ x ((ν : ℝ) * h) +
        C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h + ε_pair) * (ν : ℝ) ^ d +
      (wrapTot g β γ x ((ν : ℝ) * h) - u.payoff (wrapPot g β γ ((ν : ℝ) * h)) x) / h ^ d := by
  have hr0 : 0 ≤ g.r := zero_le_one.trans g.short.one_le
  have hh0 : 0 < h := by linarith
  have hhd_pos : 0 < h ^ d := pow_pos hh0 d
  let Q1 : Unit → Position d n → ℝ := fun _ _ => 1
  obtain ⟨β', hβ'_nn, hβ'_sum, hβ'_supp, hβ'_bd⟩ :=
    tor_pair_approx g hβ hγ hh h1 hν u Q1 hQ1
  let sp0 : ℝ := torSpread (ν := ν) g β γ h 0 * (((d : ℝ) + 3) ^ d) ^ 2 * h ^ d
  have hsp0_nn : 0 ≤ sp0 := mul_nonneg (mul_nonneg (torSpread_nonneg g hβ hγ hh0 0) (sq_nonneg _)) hhd_pos.le
  have hsp0_le : sp0 ≤ β * (((d : ℝ) + 3) ^ d) ^ 2 * Glue.oscillation g (γ * h) := by
    have h1s : torSpread (ν := ν) g β γ h 0 ≤ ∑ k : Block d ν, torSpread (ν := ν) g β γ h k :=
      Finset.single_le_sum (fun k _ => torSpread_nonneg g hβ hγ hh0 k) (Finset.mem_univ 0)
    have h2s := torSpread_sum_le g hβ hγ hh0 h1 (ν := ν)
    have h3s : torSpread (ν := ν) g β γ h 0 * h ^ d ≤ β * Glue.oscillation g (γ * h) := by
      have h1' := mul_le_mul_of_nonneg_right h1s hhd_pos.le
      have h2' := mul_le_mul_of_nonneg_right h2s hhd_pos.le
      rw [mul_assoc, div_mul_cancel₀ _ hhd_pos.ne'] at h2'
      exact h1'.trans h2'
    unfold sp0
    calc torSpread (ν := ν) g β γ h 0 * (((d : ℝ) + 3) ^ d) ^ 2 * h ^ d
        = (torSpread (ν := ν) g β γ h 0 * h ^ d) * (((d : ℝ) + 3) ^ d) ^ 2 := by ring
      _ ≤ (β * Glue.oscillation g (γ * h)) * (((d : ℝ) + 3) ^ d) ^ 2 := mul_le_mul_of_nonneg_right h3s (sq_nonneg _)
      _ = _ := by ring
  let β'' : Block d ν → ℝ := fun k => β' k + if k = 0 then sp0 else 0
  let ε_pair : ℝ := (3 : ℝ) ^ d * phiInterC g / h + 2 * β * (((d : ℝ) + 3) ^ d) ^ 2 * Glue.oscillation g (γ * h)
  have hβ''_nn (k : Block d ν) : 0 ≤ β'' k := add_nonneg (hβ'_nn k) (by split_ifs <;> linarith)
  have hβ''_sum : ∑ k : Block d ν, β'' k ≤ ε_pair := by
    unfold β'' ε_pair
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ 0]
    simp only [Finset.mem_univ, ite_true]; linarith
  have hβ''_supp (k : Block d ν) (hk_far : ⌈1 / (γ * h)⌉₊ + 2 < torDist k 0) : β'' k = 0 := by
    unfold β''
    have hne0 : k ≠ 0 := by rintro rfl; rw [torDist_self] at hk_far; omega
    rw [hβ'_supp k hk_far, if_neg hne0, add_zero]
  have hβ''_bd (z : Unit) (hz : 0 < measProb u Q1 z) (b c_b : Block d ν) (hne : b ≠ c_b) :
      |-measPair (β := β) (γ := γ) u Q1 z b c_b -
        h ^ d * (h ^ d * torLowKac g β γ h (c_b - b)) *
          measMean u Q1 z (fun y => torDensity h b y * torDensity h c_b y)| ≤ β'' (c_b - b) * h ^ d := by
    have hle : β' (c_b - b) ≤ β'' (c_b - b) := by unfold β''; split_ifs <;> linarith
    exact (hβ'_bd z hz b c_b hne).trans (mul_le_mul_of_nonneg_right hle hhd_pos.le)
  have hsp0'' : torSpread (ν := ν) g β γ h 0 * (((d : ℝ) + 3) ^ d) ^ 2 * h ^ d ≤ β'' 0 := by
    unfold β'' sp0; simp only [ite_true]; linarith [hβ'_nn 0]
  let Ptriv : Unit → TorPartition d ν := fun _ => ⟨Finset.univ, ∅, ∅⟩
  have hpl := payoff_partition_lower hβ hγ hh h1 hν u Q1 le_rfl hQ1 (fun _ => by simp [Q1]) sys1 hsb
    hβ''_nn hβ''_sum hβ''_supp hβ''_bd hsp0'' Ptriv (fun _ _ => by simp [Ptriv])
  -- Simplify Q1 terms: measProb = 1, negMulLog 1 = 0, fderiv 1 = 0, G1 = G2 = seam = 0!
  have hm1 : measProb u Q1 () = 1 := by
    unfold measProb Q1 Slice.meanPotential
    have hu (i : u.Index) : ∑ σ, ∫ y, 1 * ‖(u.wave i).val σ y‖ ^ 2 = 1 := by
      simp only [one_mul]; exact (u.unit i).1
    simp_rw [hu, mul_one]; exact u.trace
  have hG1 : phaseFreeEnergy (β := β) (γ := γ) (x := x) u Q1 le_rfl hQ1 sys1.S (fun z => (Ptriv z).A1) l = 0 := by
    simp [phaseFreeEnergy, Ptriv, sys1.ent_empty]
  have hG2 : phaseFreeEnergy (β := β) (γ := γ) (x := x) u Q1 le_rfl hQ1 sys1.S (fun z => (Ptriv z).A2) r = 0 := by
    simp [phaseFreeEnergy, Ptriv, sys1.ent_empty]
  have hseam : seamLoss (β := β) (γ := γ) u Q1 l r () (Ptriv ()) = 0 := by
    simp [seamLoss, Ptriv]
  have hfish : ∑ i, u.p i * ∑ σ, ∑ j : Fin n, ∑ a : Fin d,
      ∫ y, (∑ z : Unit, fderiv ℝ (Q1 z) y (dir j a) ^ 2 / (4 * Q1 z y)) * ‖(u.wave i).val σ y‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ =>
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ =>
        integral_eq_zero_of_ae (.of_forall fun y => by simp [Q1, fderiv_const]))
  have hent0 : ∑ z : Unit, Real.negMulLog (measProb u Q1 z) = 0 := by simp [hm1, Real.negMulLog]
  have hcardU : ((Finset.univ : Finset (Block d ν)).card : ℝ) = (ν : ℝ) ^ d := by
    simp [Fintype.card_pi, ZMod.card]
  have hpay_mean :
      c * h ^ d * ∑ b : Block d ν, measMean u Q1 () (fun y => min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) +
      (1 / 4) * h ^ d * ∑ b : Block d ν, ∑ c_b : Block d ν, (h ^ d * torLowKac g β γ h (c_b - b)) *
        measMean u Q1 () (fun y => (torDensity h b y - torDensity h c_b y) ^ 2) =
      h ^ d * labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
        (fun y _ => ∑ b : Block d ν, torPay g β γ h l r c (fun a => torDensity h a y) b) := by
    have hbm_td (b : Block d ν) := torDensity_bm (ν := ν) (n := n) h b
    have hbm_min (b : Block d ν) : BM (fun y : Position d n => min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) := by
      have h1' : BM (fun y : Position d n => (torDensity h b y - l) ^ 2) := by
        simpa only [sq] using ((hbm_td b).sub (BM.const l)).mul ((hbm_td b).sub (BM.const l))
      have h2' : BM (fun y : Position d n => (torDensity h b y - r) ^ 2) := by
        simpa only [sq] using ((hbm_td b).sub (BM.const r)).mul ((hbm_td b).sub (BM.const r))
      obtain ⟨hm1', C1, hC1⟩ := h1'; obtain ⟨hm2', C2, hC2⟩ := h2'
      refine ⟨hm1'.min hm2', max C1 C2, fun y => ?_⟩
      rcases le_total ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2) with hle | hle
      · rw [min_eq_left hle]; exact (hC1 y).trans (le_max_left _ _)
      · rw [min_eq_right hle]; exact (hC2 y).trans (le_max_right _ _)
    have hbm_d2 (b c_b : Block d ν) : BM (fun y : Position d n => (torDensity h b y - torDensity h c_b y) ^ 2) := by
      simpa only [sq] using ((hbm_td b).sub (hbm_td c_b)).mul ((hbm_td b).sub (hbm_td c_b))
    have hlhs_m :
        c * ∑ b : Block d ν, measMean u Q1 () (fun y => min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) +
        (1 / 4) * ∑ b : Block d ν, ∑ c_b : Block d ν, (h ^ d * torLowKac g β γ h (c_b - b)) *
          measMean u Q1 () (fun y => (torDensity h b y - torDensity h c_b y) ^ 2) =
        measMean u Q1 () (fun y => ∑ b : Block d ν, torPay g β γ h l r c (fun a => torDensity h a y) b) := by
      have htor_eq (y : Position d n) :
          ∑ b : Block d ν, torPay g β γ h l r c (fun a => torDensity h a y) b =
          c * (∑ b : Block d ν, min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) +
          (1 / 4) * ∑ b : Block d ν, ∑ c_b : Block d ν, (h ^ d * torLowKac g β γ h (c_b - b)) *
            (torDensity h b y - torDensity h c_b y) ^ 2 := by
        unfold torPay
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        congr 2; refine Finset.sum_congr rfl fun b _ => ?_
        exact Finset.sum_equiv (Equiv.addLeft b) (fun _ => by simp) (fun k _ => by simp [add_sub_cancel_left])
      simp_rw [htor_eq]
      rw [measMean_add (hQ1 ()) ((BM.const c).mul (BM.sum _ fun b _ => hbm_min b))
        ((BM.const _).mul (BM.sum _ fun b _ => BM.sum _ fun c_b _ => (BM.const _).mul (hbm_d2 b c_b))),
        measMean_const_mul, measMean_const_mul,
        measMean_finset_sum (hQ1 ()) _ _ fun b _ => hbm_min b,
        measMean_finset_sum (hQ1 ()) _ _ fun b _ => BM.sum _ fun c_b _ => (BM.const _).mul (hbm_d2 b c_b)]
      congr 2; refine Finset.sum_congr rfl fun b _ => ?_
      rw [measMean_finset_sum (hQ1 ()) _ _ fun c_b _ => (BM.const _).mul (hbm_d2 b c_b)]
      refine Finset.sum_congr rfl fun c_b _ => (measMean_const_mul _ _).symm
    have hm_eq_lm : measMean u Q1 () (fun y => ∑ b : Block d ν, torPay g β γ h l r c (fun a => torDensity h a y) b) =
        labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
          (fun y _ => ∑ b : Block d ν, torPay g β γ h l r c (fun a => torDensity h a y) b) := by
      unfold measMean labelMean Slice.meanPotential Q1
      rw [hm1, inv_one, one_mul]
      refine Finset.sum_congr rfl fun i _ => congrArg (u.p i * ·) (Finset.sum_congr rfl fun σ _ =>
        integral_congr_ae (.of_forall fun y => ?_))
      dsimp only; rw [one_mul, ← Finset.sum_mul, familyProb_sum_one, one_mul]
    rw [← hm_eq_lm, ← hlhs_m]; ring
  rw [hG1, hG2, hfish, hent0, Fintype.sum_unique, Fintype.sum_unique] at hpl
  simp only [Ptriv, hm1, one_mul, hcardU, hseam, sub_zero, add_zero, mul_zero] at hpl
  rw [hpay_mean] at hpl
  have hwt_eq : wrapPressure g β γ x ((ν : ℝ) * h) * (ν : ℝ) ^ d * h ^ d = wrapTot g β γ x ((ν : ℝ) * h) := by
    unfold wrapPressure
    have hνd : ((ν : ℝ) ^ d) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne ν))
    rw [mul_pow]; field_simp [hνd, hhd_pos.ne']
  rw [← mul_le_mul_iff_right₀ hhd_pos]
  have hdiv : ((wrapTot g β γ x ((ν : ℝ) * h) - u.payoff (wrapPot g β γ ((ν : ℝ) * h)) x) / h ^ d) * h ^ d =
      wrapTot g β γ x ((ν : ℝ) * h) - u.payoff (wrapPot g β γ ((ν : ℝ) * h)) x := div_mul_cancel₀ _ hhd_pos.ne'
  nlinarith [hpl, hwt_eq, hdiv]

/-- Phase density variance bound (Lemma 3.10(c)) for `A1` (with `ρ = l`) and `A2` (with `ρ = r`). -/
lemma phase_var_bound [NeZero ν] (hd : 2 ≤ d)
    (g : Gas d) {β γ h δ R_sm l r ζ c b_cn B D Kb : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsCutoff ψ) (hβ : 0 < β) (hγ : 0 < γ) (hh : g.r + 5 ≤ h) (hγh : γ * h = δ)
    (hR : 2 * h ≤ R_sm) (hlr : l < r) (hζ : ζ = (r - l) / 16)
    (hc : 0 < c) (hbcn : 0 < b_cn) (hB : 0 ≤ B) (hKb : ∀ s, |deriv bump1D s| ≤ Kb)
    {R_w J N cutD : ℕ} (hRw : 1 ≤ R_w) (hRν : R_w ≤ ν) (hcutR : cutD ≤ R_w)
    (h2R : 2 * R_sm < (ν : ℝ) * h) (hRJ : R_sm / h ≤ (J : ℝ)) (hDν : 2 * D0 δ + 2 < ν)
    (hsm_close : ((radiusSet d 1).card : ℝ) * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d * (h / R_sm) ≤ ζ)
    (hpatch : ∀ x x' : Site d, Near J x x' →
      ∃ (K : Finset (Site d)) (lam : ℝ),
        0 ≤ lam ∧ b_cn ≤ lam * K.card ∧
        K ⊆ Walls.cube x (D0 δ) ∧ K ⊆ Walls.cube x' (D0 δ) ∧
        ∀ w ∈ K, lam ≤ h ^ d * linkFactor g β γ h (w - x) ∧
          lam ≤ h ^ d * linkFactor g β γ h (w - x'))
    (u : Canonical g (cube d ((ν : ℝ) * h)) n)
    (hQ : ∀ P_part, Outcome (torPartProb (ν := ν) (n := n) hd ψ B ζ l r R_sm h hRw N cutD P_part) D) :
    let Q := torPartProb (ν := ν) (n := n) hd ψ B ζ l r R_sm h hRw N cutD
    let M₀ : ℝ := ((d : ℝ) + 3) ^ d
    let Cap : ℝ := M₀ + max |l| |r|
    let C₂ : ℝ := max (1 / c) (8 * Cap ^ 2 / (b_cn * ζ ^ 2))
    let E_pay : ℝ := labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
      (fun y _ => ∑ b : Block d ν, torPay g β γ h l r c (fun a => torDensity h a y) b)
    let E_hid : ℝ := labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
      (fun _ lbl => ((torHidden lbl R_w N).card : ℝ))
    (∑ P_part : TorPartition d ν, measProb u Q P_part *
      ∑ b ∈ P_part.A1, measMean u Q P_part (fun y => (torDensity h b y - l) ^ 2) ≤
      2 * C₂ * E_pay + Cap ^ 2 * E_hid + Cap ^ 2 * (ν : ℝ) ^ d * Real.exp (-B / 2)) ∧
    (∑ P_part : TorPartition d ν, measProb u Q P_part *
      ∑ b ∈ P_part.A2, measMean u Q P_part (fun y => (torDensity h b y - r) ^ 2) ≤
      2 * C₂ * E_pay + Cap ^ 2 * E_hid + Cap ^ 2 * (ν : ℝ) ^ d * Real.exp (-B / 2)) := by
  classical
  intro Q M₀ Cap C₂ E_pay E_hid
  have hr0 : 0 ≤ g.r := zero_le_one.trans g.short.one_le
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := zero_lt_one.trans_le hh1
  have hhd_pos : 0 < h ^ d := pow_pos hh0 d
  have hR0 : 0 < R_sm := by linarith
  have hζ0 : 0 < ζ := by linarith
  have hρ_gap : 4 * ζ ≤ |l - r| := by rw [abs_of_neg (by linarith)]; linarith
  have hC2_nn : 0 ≤ C₂ := le_trans (by positivity) (le_max_left _ _)
  have hbm_td (b : Block d ν) := torDensity_bm (ν := ν) (n := n) h b
  have hbm_pay (b : Block d ν) : BM (fun y : Position d n => torPay g β γ h l r c (fun a => torDensity h a y) b) := by
    unfold torPay
    have hmin : BM (fun y : Position d n => min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) := by
      have h1' : BM (fun y : Position d n => (torDensity h b y - l) ^ 2) := by
        simpa only [sq] using ((hbm_td b).sub (BM.const l)).mul ((hbm_td b).sub (BM.const l))
      have h2' : BM (fun y : Position d n => (torDensity h b y - r) ^ 2) := by
        simpa only [sq] using ((hbm_td b).sub (BM.const r)).mul ((hbm_td b).sub (BM.const r))
      obtain ⟨hm1', C1, hC1⟩ := h1'; obtain ⟨hm2', C2, hC2⟩ := h2'
      refine ⟨hm1'.min hm2', max C1 C2, fun y => ?_⟩
      rcases le_total ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2) with hle | hle
      · rw [min_eq_left hle]; exact (hC1 y).trans (le_max_left _ _)
      · rw [min_eq_right hle]; exact (hC2 y).trans (le_max_right _ _)
    refine ((BM.const c).mul hmin).add ((BM.const (1 / 4 : ℝ)).mul (BM.sum Finset.univ fun k _ =>
      (BM.const (h ^ d * torLowKac g β γ h k)).mul ?_))
    simpa only [sq] using ((hbm_td b).sub (hbm_td (b + k))).mul ((hbm_td b).sub (hbm_td (b + k)))
  have hbm_globF (lbl : Block d ν → Fin 3) :
      BM (fun y : Position d n => ((Finset.univ.filter fun b : Block d ν =>
        IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b)).card : ℝ)) := by
    have heq : (fun y : Position d n => ((Finset.univ.filter fun b : Block d ν =>
        IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b)).card : ℝ)) =
        fun y => ∑ b : Block d ν, if IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b) then (1 : ℝ) else 0 := by
      funext y; simp [Finset.sum_ite]
    rw [heq]
    refine BM.sum Finset.univ fun b _ => ⟨Measurable.ite ?_ measurable_const measurable_const, 1, fun _ => by split_ifs <;> norm_num⟩
    have hcont : Continuous (fun y : Position d n => torSmooth R_sm h b y) := (torSmooth_smooth R_sm h b).continuous
    have hlbl : lbl b = 0 ∨ lbl b = 1 ∨ lbl b = 2 := by omega
    rcases hlbl with h0 | h1 | h2
    · have hset : {a : Position d n | IsFalseLabel ζ l r (torSmooth R_sm h b a) (lbl b)} =
          {a : Position d n | 2 * ζ < |torSmooth R_sm h b a - l|} := by
        ext a; simp [IsFalseLabel, h0]
      rw [hset]; exact isOpen_lt continuous_const ((hcont.sub continuous_const).abs) |>.measurableSet
    · have hset : {a : Position d n | IsFalseLabel ζ l r (torSmooth R_sm h b a) (lbl b)} =
          {a : Position d n | 2 * ζ < |torSmooth R_sm h b a - r|} := by
        ext a; simp [IsFalseLabel, h1]
      rw [hset]; exact isOpen_lt continuous_const ((hcont.sub continuous_const).abs) |>.measurableSet
    · have hset : {a : Position d n | IsFalseLabel ζ l r (torSmooth R_sm h b a) (lbl b)} =
          {a : Position d n | |torSmooth R_sm h b a - l| < ζ} ∪
          {a : Position d n | |torSmooth R_sm h b a - r| < ζ} := by
        ext a; simp [IsFalseLabel, h2]
      rw [hset]
      exact (isOpen_lt ((hcont.sub continuous_const).abs) continuous_const).measurableSet.union
        (isOpen_lt ((hcont.sub continuous_const).abs) continuous_const).measurableSet
  -- Expected number of global false labels ≤ ν^d * exp(-B / 2)!
  have hE_globF : labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
      (fun y lbl => ((Finset.univ.filter fun b : Block d ν =>
        IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b)).card : ℝ)) ≤
      (ν : ℝ) ^ d * Real.exp (-B / 2) := by
    rw [← labelMean_const (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ ((ν : ℝ) ^ d * Real.exp (-B / 2))]
    unfold labelMean
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) (u.nonneg i)
    have hint1 := Tensor.integrable_bm (u.wave i)
      (BM.sum Finset.univ fun lbl _ => (familyProb_torSmooth_bm (B := B) (R_sm := R_sm) (h := h) (l := l) (r := r) hψ hζ0 lbl).mul (hbm_globF lbl)) σ
    have hint2 := Tensor.integrable_bm (u.wave i)
      (BM.sum (Finset.univ : Finset (Block d ν → Fin 3)) fun lbl _ => (familyProb_torSmooth_bm (B := B) (R_sm := R_sm) (h := h) (l := l) (r := r) hψ hζ0 lbl).mul (BM.const ((ν : ℝ) ^ d * Real.exp (-B / 2)))) σ
    refine integral_mono_ae hint1 hint2 (.of_forall fun y => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [← Finset.sum_mul, familyProb_sum_one, one_mul]
    have hcard_eq (lbl : Block d ν → Fin 3) :
        ((Finset.univ.filter fun b : Block d ν => IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b)).card : ℝ) =
        ∑ b : Block d ν, if IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b) then (1 : ℝ) else 0 := by
      simp [Finset.sum_ite]
    simp_rw [hcard_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hb_le (b : Block d ν) :
        ∑ lbl : Block d ν → Fin 3, familyProb (labelProb ψ B ζ l r) (fun c_b => torSmooth R_sm h c_b y) lbl *
          (if IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b) then (1 : ℝ) else 0) ≤
        Real.exp (-B / 2) := by
      have h1 := familyProb_all_false_le hψ hB hζ0 hρ_gap (fun c_b => torSmooth R_sm h c_b y) {b}
      simp only [Finset.card_singleton, pow_one, Finset.mem_singleton, forall_eq] at h1
      refine (le_of_eq ?_).trans h1
      have hrw (lbl : Block d ν → Fin 3) :
          familyProb (labelProb ψ B ζ l r) (fun c_b => torSmooth R_sm h c_b y) lbl *
            (if IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b) then (1 : ℝ) else 0) =
          if IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b) then
            familyProb (labelProb ψ B ζ l r) (fun c_b => torSmooth R_sm h c_b y) lbl else 0 := by
        split_ifs <;> ring
      simp_rw [hrw]
      exact (Finset.sum_filter ..).symm
    calc ∑ b : Block d ν, _ ≤ ∑ _b : Block d ν, Real.exp (-B / 2) := Finset.sum_le_sum fun b _ => hb_le b
      _ = (ν : ℝ) ^ d * Real.exp (-B / 2) := by simp [Fintype.card_pi, ZMod.card]
  -- Helper proving the bound for either side (side 1: A1, l, 0; side 2: A2, r, 1)!
  have hside (sel : TorPartition d ν → Finset (Block d ν)) (ρ : ℝ) (f : Fin 3)
      (hρ : ρ = l ∨ ρ = r)
      (hlbl_in : ∀ lbl (b : Block d ν), b ∈ sel (buildPartition hd lbl hRw N cutD) →
        b ∉ torHidden lbl R_w N → lbl b = f)
      (hfl_of : ∀ m_v : ℝ, ¬ IsFalseLabel ζ l r m_v f → |m_v - ρ| ≤ 2 * ζ) :
      ∑ P_part : TorPartition d ν, measProb u Q P_part *
        ∑ b ∈ sel P_part, measMean u Q P_part (fun y => (torDensity h b y - ρ) ^ 2) ≤
      2 * C₂ * E_pay + Cap ^ 2 * E_hid + Cap ^ 2 * (ν : ℝ) ^ d * Real.exp (-B / 2) := by
    have hsq_bm (b : Block d ν) : BM (fun y : Position d n => (torDensity h b y - ρ) ^ 2) := by
      simpa only [sq] using ((hbm_td b).sub (BM.const ρ)).mul ((hbm_td b).sub (BM.const ρ))
    have hlhs_eq : ∑ P_part : TorPartition d ν, measProb u Q P_part *
          ∑ b ∈ sel P_part, measMean u Q P_part (fun y => (torDensity h b y - ρ) ^ 2) =
        labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
          (fun y lbl => ∑ b ∈ sel (buildPartition hd lbl hRw N cutD), (torDensity h b y - ρ) ^ 2) := by
      rw [← expected_partition_eq_labelMean hd u hRw N cutD hQ
        (fun P_part y => ∑ b ∈ sel P_part, (torDensity h b y - ρ) ^ 2)
        (fun P_part => BM.sum _ fun b _ => hsq_bm b)]
      refine Finset.sum_congr rfl fun P_part _ => congrArg (measProb u Q P_part * ·) ?_
      exact (measMean_finset_sum (hQ P_part) _ _ fun b _ => hsq_bm b).symm
    rw [hlhs_eq]
    have hpt := labelMean_mono_ae (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) hψ hζ0 u
      (fun lbl => BM.sum _ fun b _ => hsq_bm b)
      (fun lbl => (((BM.const (2 * C₂)).mul (BM.sum Finset.univ fun b _ => hbm_pay b)).add
        ((BM.const (Cap ^ 2)).mul (BM.const ((torHidden lbl R_w N).card : ℝ)))).add
        ((BM.const (Cap ^ 2)).mul (hbm_globF lbl)))
      fun y hy_sep hy_cube lbl => by
        let u_y : Block d ν → ℝ := fun b => torDensity h b y
        let m_y : Block d ν → ℝ := fun b => torSmooth R_sm h b y
        let pay_y : Block d ν → ℝ := torPay g β γ h l r c u_y
        have hpay_nn (b : Block d ν) : 0 ≤ pay_y b := torPay_nonneg g hβ hγ hh0 hc.le u_y b
        have hu_cap (b : Block d ν) : |u_y b - ρ| ≤ Cap := by
          have hocc : ((occupants h (torLift b) y).card : ℝ) ≤ cellCount d h :=
            card_le_cellCount hy_sep _ (fun a => h * ((torLift b a : ℤ) : ℝ)) hh0.le fun i hi a => by
              have := (mem_selected.mp hi) a (mem_univ _); exact ⟨this.1, this.2.le⟩
          have hu_le : u_y b ≤ M₀ := by
            unfold u_y torDensity M₀; rw [div_le_iff₀ hhd_pos]
            have hc1 : cellCount d h ≤ ((d : ℝ) + 3) ^ d * h ^ d := by
              unfold cellCount; rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) d
            exact hocc.trans hc1
          have hu_nn : 0 ≤ u_y b := div_nonneg (Nat.cast_nonneg _) hhd_pos.le
          have hρm : |ρ| ≤ max |l| |r| := by rcases hρ with rfl | rfl; exact le_max_left _ _; exact le_max_right _ _
          exact (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg hu_nn]; exact hu_le) hρm)
        have hterm (b : Block d ν) (hb : b ∈ sel (buildPartition hd lbl hRw N cutD)) :
            (u_y b - ρ) ^ 2 ≤ C₂ * (pay_y b + torAvg R_sm h pay_y b) +
              (if b ∈ torHidden lbl R_w N then Cap ^ 2 else 0) +
              (if IsFalseLabel ζ l r (m_y b) (lbl b) then Cap ^ 2 else 0) := by
          by_cases hH : b ∈ torHidden lbl R_w N
          · rw [if_pos hH]
            have h1 : (u_y b - ρ) ^ 2 ≤ Cap ^ 2 := by
              rw [← sq_abs (u_y b - ρ)]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_cap b) 2
            have h2 : 0 ≤ C₂ * (pay_y b + torAvg R_sm h pay_y b) :=
              mul_nonneg hC2_nn (add_nonneg (hpay_nn b) (Finset.sum_nonneg fun _ _ => mul_nonneg (torWeight_nonneg _ _ _) (hpay_nn _)))
            have h3 : 0 ≤ if IsFalseLabel ζ l r (m_y b) (lbl b) then Cap ^ 2 else 0 := by split_ifs <;> positivity
            linarith
          · by_cases hF : IsFalseLabel ζ l r (m_y b) (lbl b)
            · rw [if_pos hF]
              have h1 : (u_y b - ρ) ^ 2 ≤ Cap ^ 2 := by
                rw [← sq_abs (u_y b - ρ)]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_cap b) 2
              have h2 : 0 ≤ C₂ * (pay_y b + torAvg R_sm h pay_y b) :=
                mul_nonneg hC2_nn (add_nonneg (hpay_nn b) (Finset.sum_nonneg fun _ _ => mul_nonneg (torWeight_nonneg _ _ _) (hpay_nn _)))
              have h3 : 0 ≤ if b ∈ torHidden lbl R_w N then Cap ^ 2 else 0 := by split_ifs <;> positivity
              linarith
            · have hlb : lbl b = f := hlbl_in lbl b hb hH
              rw [hlb] at hF
              have hnear : |m_y b - ρ| ≤ 2 * ζ := hfl_of (m_y b) hF
              have hcl : |m_y b - torAvg R_sm h u_y b| ≤ ζ := (torSmooth_close hR hh1 h2R hKb hy_sep hy_cube b).trans hsm_close
              have hvar := tor_avg_sq_le (l := l) (r := r) g hβ hγ hh0 hR0 hc.le hbcn h2R hRJ hDν hpatch u_y b
              have hmin_le : c * min ((u_y b - l) ^ 2) ((u_y b - r) ^ 2) ≤ pay_y b := by
                unfold pay_y torPay
                have hnn : 0 ≤ (1 / 4 : ℝ) * ∑ k : Block d ν, (h ^ d * torLowKac g β γ h k) * (u_y b - u_y (b + k)) ^ 2 :=
                  mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg hhd_pos.le (torLowKac_nonneg g hβ hγ hh0 k)) (sq_nonneg _))
                linarith
              have hpab_nn : 0 ≤ torAvg R_sm h pay_y b :=
                Finset.sum_nonneg fun _ _ => mul_nonneg (torWeight_nonneg _ _ _) (hpay_nn _)
              have hbn := bad_near_phase hlr hζ hc hbcn (by unfold Cap M₀; positivity) hρ (hu_cap b)
                (hpay_nn b) hpab_nn hmin_le hvar hcl hnear
              have h3 : 0 ≤ if b ∈ torHidden lbl R_w N then Cap ^ 2 else 0 := by split_ifs <;> positivity
              have h4 : 0 ≤ if IsFalseLabel ζ l r (m_y b) (lbl b) then Cap ^ 2 else 0 := by split_ifs <;> positivity
              linarith
        calc ∑ b ∈ sel (buildPartition hd lbl hRw N cutD), (u_y b - ρ) ^ 2
            ≤ ∑ b ∈ sel (buildPartition hd lbl hRw N cutD),
                (C₂ * (pay_y b + torAvg R_sm h pay_y b) +
                 (if b ∈ torHidden lbl R_w N then Cap ^ 2 else 0) +
                 (if IsFalseLabel ζ l r (m_y b) (lbl b) then Cap ^ 2 else 0)) := Finset.sum_le_sum hterm
          _ ≤ ∑ b : Block d ν,
                (C₂ * (pay_y b + torAvg R_sm h pay_y b) +
                 (if b ∈ torHidden lbl R_w N then Cap ^ 2 else 0) +
                 (if IsFalseLabel ζ l r (m_y b) (lbl b) then Cap ^ 2 else 0)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => by
                refine add_nonneg (add_nonneg (mul_nonneg hC2_nn (add_nonneg (hpay_nn b)
                  (Finset.sum_nonneg fun _ _ => mul_nonneg (torWeight_nonneg _ _ _) (hpay_nn _)))) ?_) ?_ <;>
                (split_ifs <;> positivity)
          _ = C₂ * (∑ b : Block d ν, pay_y b + ∑ b : Block d ν, torAvg R_sm h pay_y b) +
              Cap ^ 2 * ((torHidden lbl R_w N).card : ℝ) +
              Cap ^ 2 * ((Finset.univ.filter fun b : Block d ν => IsFalseLabel ζ l r (m_y b) (lbl b)).card : ℝ) := by
              have hH_sum : ∑ b : Block d ν, (if b ∈ torHidden lbl R_w N then Cap ^ 2 else 0) =
                  Cap ^ 2 * ((torHidden lbl R_w N).card : ℝ) := by
                have hH_eq : Finset.univ.filter (fun b : Block d ν => b ∈ torHidden lbl R_w N) =
                    torHidden lbl R_w N := by ext b; simp
                rw [← Finset.sum_filter, hH_eq, Finset.sum_const, nsmul_eq_mul, mul_comm]
              have hF_sum : ∑ b : Block d ν, (if IsFalseLabel ζ l r (m_y b) (lbl b) then Cap ^ 2 else 0) =
                  Cap ^ 2 * ((Finset.univ.filter fun b : Block d ν => IsFalseLabel ζ l r (m_y b) (lbl b)).card : ℝ) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hH_sum, hF_sum]
          _ ≤ 2 * C₂ * (∑ b : Block d ν, pay_y b) + Cap ^ 2 * ((torHidden lbl R_w N).card : ℝ) +
              Cap ^ 2 * ((Finset.univ.filter fun b : Block d ν => IsFalseLabel ζ l r (m_y b) (lbl b)).card : ℝ) := by
              have havg_le : ∑ b : Block d ν, torAvg R_sm h pay_y b ≤ ∑ b : Block d ν, pay_y b := by
                refine (sum_torAvg_le hR0 hh0 h2R hRJ hpay_nn Finset.univ).trans ?_
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hpay_nn _
              nlinarith
    rw [labelMean_add hψ hζ0 u
      (fun lbl => ((BM.const (2 * C₂)).mul (BM.sum Finset.univ fun b _ => hbm_pay b)).add
        ((BM.const (Cap ^ 2)).mul (BM.const ((torHidden lbl R_w N).card : ℝ))))
      (fun lbl => (BM.const (Cap ^ 2)).mul (hbm_globF lbl)),
      labelMean_add hψ hζ0 u
        (fun lbl => (BM.const (2 * C₂)).mul (BM.sum Finset.univ fun b _ => hbm_pay b))
        (fun lbl => (BM.const (Cap ^ 2)).mul (BM.const ((torHidden lbl R_w N).card : ℝ))),
      labelMean_const_mul, labelMean_const_mul, labelMean_const_mul] at hpt
    have hmul := mul_le_mul_of_nonneg_left hE_globF (sq_nonneg Cap)
    linarith
  -- Verify hlbl_in for A1 (tag 1, label 0) and A2 (tag 2, label 1)!
  have hlbl_A1 (lbl : Block d ν → Fin 3) (b : Block d ν)
      (hb : b ∈ (buildPartition hd lbl hRw N cutD).A1) (hnotH : b ∉ torHidden lbl R_w N) : lbl b = 0 := by
    have hspec := (tor_domain_types hd lbl hRw N).2.choose_spec
    rcases (Finset.mem_filter.mp hb).2 with ⟨hnotΓ, ht1⟩ | ⟨hbΓ, hdep, c_b, hc_notΓ, htc1, hdc⟩
    · have hst := hspec.2.1 b hnotΓ hnotH
      rw [← torType_eq_choose hd lbl hRw N hnotΓ, ht1] at hst
      unfold siteType at hst; split_ifs at hst with h0
      · exact h0 b (by rw [torProj_torLift, torDist_self]; exact Nat.zero_le _)
      · omega
    · obtain ⟨c₁, hc1_notΓ, hdist1, _, h10, _⟩ := wall_label_of_depth hd lbl hRw N hRν hbΓ (hdep.trans hcutR)
      have h12 : torType hd lbl hRw N c₁ = 1 ∨ torType hd lbl hRw N c₁ = 2 := by
        rw [torType_eq_choose hd lbl hRw N hc1_notΓ]; exact hspec.1 c₁ hc1_notΓ
      rcases h12 with ht1 | ht2
      · exact h10 ht1
      · exfalso
        have hap := domains_apart hd lbl hRw N hc_notΓ htc1 hc1_notΓ ht2
        have htri := torDist_triangle c_b b c₁; rw [torDist_symm c_b b] at htri; omega
  have hlbl_A2 (lbl : Block d ν → Fin 3) (b : Block d ν)
      (hb : b ∈ (buildPartition hd lbl hRw N cutD).A2) (hnotH : b ∉ torHidden lbl R_w N) : lbl b = 1 := by
    have hspec := (tor_domain_types hd lbl hRw N).2.choose_spec
    rcases (Finset.mem_filter.mp hb).2 with ⟨hnotΓ, ht2⟩ | ⟨hbΓ, hdep, c_b, hc_notΓ, htc2, hdc⟩
    · have hst := hspec.2.1 b hnotΓ hnotH
      rw [← torType_eq_choose hd lbl hRw N hnotΓ, ht2] at hst
      unfold siteType at hst; split_ifs at hst with h0 h1
      · omega
      · exact h1 b (by rw [torProj_torLift, torDist_self]; exact Nat.zero_le _)
    · obtain ⟨c₁, hc1_notΓ, hdist1, _, _, h21⟩ := wall_label_of_depth hd lbl hRw N hRν hbΓ (hdep.trans hcutR)
      have h12 : torType hd lbl hRw N c₁ = 1 ∨ torType hd lbl hRw N c₁ = 2 := by
        rw [torType_eq_choose hd lbl hRw N hc1_notΓ]; exact hspec.1 c₁ hc1_notΓ
      rcases h12 with ht1 | ht2
      · exfalso
        have hap := domains_apart hd lbl hRw N hc1_notΓ ht1 hc_notΓ htc2
        have htri := torDist_triangle c₁ b c_b; rw [torDist_symm c₁ b] at htri; omega
      · exact h21 ht2
  exact ⟨hside TorPartition.A1 l 0 (Or.inl rfl) hlbl_A1 (fun m h => by unfold IsFalseLabel at h; push Not at h; exact h.1 rfl),
    hside TorPartition.A2 r 1 (Or.inr rfl) hlbl_A2 (fun m h => by unfold IsFalseLabel at h; push Not at h; exact h.2.1 rfl)⟩

set_option maxHeartbeats 400000 in
/-- Markov + Cauchy–Schwarz + `partition_isoperimetry`: when `|(n : ℝ) / (ν * h)^d - m| ≤ ε / 8`
with `m ∈ [l + ε, r - ε]`, and `ε₂` and `W / ν^d` are small enough, BOTH phase fractions satisfy
`θ₁, θ₂ ≥ ε / (4 * (r - l))` AND the expected wall volume satisfies
`W ≥ (ε ^ 2 / (8 * d * (r - l) ^ 2)) * ν ^ (d - 1)`! -/
lemma markov_iso_and_fractions [NeZero ν] (hd : 2 ≤ d) (hν2 : 2 ≤ ν)
    {g : Gas d} {R_sm h B ζ l r m ε ε₂ D : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsCutoff ψ) (hh : 1 ≤ h) (hζ : 0 < ζ) (hlr : l < r) (hε : 0 < ε)
    (hm_lo : l + ε ≤ m) (hm_hi : m ≤ r - ε)
    (hn_close : |(n : ℝ) / ((ν : ℝ) * h) ^ d - m| ≤ ε / 8)
    {R_w N cutD : ℕ} (hRw : 1 ≤ R_w)
    (u : Canonical g (cube d ((ν : ℝ) * h)) n)
    (hQ : ∀ P_part, Outcome (torPartProb (ν := ν) (n := n) hd ψ B ζ l r R_sm h hRw N cutD P_part) D)
    (hvar1 : ∑ P_part : TorPartition d ν, measProb u (torPartProb (ν := ν) (n := n) hd ψ B ζ l r R_sm h hRw N cutD) P_part *
      ∑ b ∈ P_part.A1, measMean u (torPartProb (ν := ν) (n := n) hd ψ B ζ l r R_sm h hRw N cutD) P_part (fun y => (torDensity h b y - l) ^ 2) ≤
      ε₂ * (ν : ℝ) ^ d)
    (hvar2 : ∑ P_part : TorPartition d ν, measProb u (torPartProb (ν := ν) (n := n) hd ψ B ζ l r R_sm h hRw N cutD) P_part *
      ∑ b ∈ P_part.A2, measMean u (torPartProb (ν := ν) (n := n) hd ψ B ζ l r R_sm h hRw N cutD) P_part (fun y => (torDensity h b y - r) ^ 2) ≤
      ε₂ * (ν : ℝ) ^ d)
    (hε₂_small : 2 * ε₂ ≤ (1 / 4) * (ε / 8) ^ 2)
    (hW_small : let Cap := ((d : ℝ) + 3) ^ d + max |l| |r|;
      labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
        (fun _ lbl => ((torVisWall lbl R_w N).card : ℝ)) / (ν : ℝ) ^ d ≤
      (1 / 4) * (ε / (8 * (Cap + 1)))) :
    let Q := torPartProb (ν := ν) (n := n) hd ψ B ζ l r R_sm h hRw N cutD
    let W := labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
      (fun _ lbl => ((torVisWall lbl R_w N).card : ℝ))
    (ε / (4 * (r - l)) ≤ (∑ P_part : TorPartition d ν, measProb u Q P_part * (P_part.A1.card : ℝ)) / (ν : ℝ) ^ d) ∧
    (ε / (4 * (r - l)) ≤ (∑ P_part : TorPartition d ν, measProb u Q P_part * (P_part.A2.card : ℝ)) / (ν : ℝ) ^ d) ∧
    (ε ^ 2 / (8 * (d : ℝ) * (r - l) ^ 2) * (ν : ℝ) ^ (d - 1) ≤ W) := by
  classical
  intro Q W
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hhd_pos : 0 < h ^ d := pow_pos hh0 d
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (NeZero.pos ν)
  have hνd_pos : (0 : ℝ) < (ν : ℝ) ^ d := pow_pos hν_pos d
  let M₀ : ℝ := ((d : ℝ) + 3) ^ d
  let Cap : ℝ := M₀ + max |l| |r|
  have hCap_pos : 0 < Cap + 1 := by unfold Cap M₀; positivity
  have hbm_td (b : Block d ν) := torDensity_bm (ν := ν) (n := n) h b
  let D_obs (y : Position d n) (lbl : Block d ν → Fin 3) : ℝ :=
    let P := buildPartition hd lbl hRw N cutD
    ((∑ b ∈ P.A1, (torDensity h b y - l) ^ 2) + (∑ b ∈ P.A2, (torDensity h b y - r) ^ 2)) / (ν : ℝ) ^ d
  have hbm_D (lbl : Block d ν → Fin 3) : BM (fun y => D_obs y lbl) := by
    unfold D_obs
    refine (((BM.sum (buildPartition hd lbl hRw N cutD).A1 fun b _ => by
        simpa only [sq] using ((hbm_td b).sub (BM.const l)).mul ((hbm_td b).sub (BM.const l))).add
      (BM.sum (buildPartition hd lbl hRw N cutD).A2 fun b _ => by
        simpa only [sq] using ((hbm_td b).sub (BM.const r)).mul ((hbm_td b).sub (BM.const r)))).mul
      (BM.const (((ν : ℝ) ^ d)⁻¹))).congr fun y => by simp only [div_eq_mul_inv, sq]
  -- E[D_obs] ≤ 2 * ε₂!
  have hED_le : labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ D_obs ≤ 2 * ε₂ := by
    have h1 : labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
        (fun y lbl => ∑ b ∈ (buildPartition hd lbl hRw N cutD).A1, (torDensity h b y - l) ^ 2) ≤ ε₂ * (ν : ℝ) ^ d := by
      rw [← expected_partition_eq_labelMean hd u hRw N cutD hQ
        (fun P y => ∑ b ∈ P.A1, (torDensity h b y - l) ^ 2)
        (fun P => BM.sum _ fun b _ => by simpa only [sq] using ((hbm_td b).sub (BM.const l)).mul ((hbm_td b).sub (BM.const l)))]
      refine (le_of_eq ?_).trans hvar1
      refine Finset.sum_congr rfl fun P _ => congrArg (measProb u Q P * ·)
        (measMean_finset_sum (hQ P) _ _ fun b _ => by
          simpa only [sq] using ((hbm_td b).sub (BM.const l)).mul ((hbm_td b).sub (BM.const l)))
    have h2 : labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
        (fun y lbl => ∑ b ∈ (buildPartition hd lbl hRw N cutD).A2, (torDensity h b y - r) ^ 2) ≤ ε₂ * (ν : ℝ) ^ d := by
      rw [← expected_partition_eq_labelMean hd u hRw N cutD hQ
        (fun P y => ∑ b ∈ P.A2, (torDensity h b y - r) ^ 2)
        (fun P => BM.sum _ fun b _ => by simpa only [sq] using ((hbm_td b).sub (BM.const r)).mul ((hbm_td b).sub (BM.const r)))]
      refine (le_of_eq ?_).trans hvar2
      refine Finset.sum_congr rfl fun P _ => congrArg (measProb u Q P * ·)
        (measMean_finset_sum (hQ P) _ _ fun b _ => by
          simpa only [sq] using ((hbm_td b).sub (BM.const r)).mul ((hbm_td b).sub (BM.const r)))
    have hD_eq : D_obs = fun y lbl => (((ν : ℝ) ^ d)⁻¹) *
        ((∑ b ∈ (buildPartition hd lbl hRw N cutD).A1, (torDensity h b y - l) ^ 2) +
         (∑ b ∈ (buildPartition hd lbl hRw N cutD).A2, (torDensity h b y - r) ^ 2)) := by
      funext y lbl; unfold D_obs; ring
    rw [hD_eq, labelMean_const_mul, labelMean_add hψ hζ u
      (fun lbl => BM.sum _ fun b _ => by simpa only [sq] using ((hbm_td b).sub (BM.const l)).mul ((hbm_td b).sub (BM.const l)))
      (fun lbl => BM.sum _ fun b _ => by simpa only [sq] using ((hbm_td b).sub (BM.const r)).mul ((hbm_td b).sub (BM.const r)))]
    rw [inv_mul_le_iff₀ hνd_pos]; linarith
  -- Pointwise lower bound on good configurations (D_obs ≤ (ε/8)^2 and (Cap+1) * |Γ|/ν^d ≤ ε/8):
  let Good (y : Position d n) (lbl : Block d ν → Fin 3) : Prop :=
    D_obs y lbl ≤ (ε / 8) ^ 2 ∧ (Cap + 1) * (((torVisWall lbl R_w N).card : ℝ) / (ν : ℝ) ^ d) ≤ ε / 8
  -- Pointwise Markov indicator: 1 - D_obs / (ε/8)^2 - (Cap+1)*(|Γ|/ν^d) / (ε/8) ≤ 1_Good!
  let markov_fn (y : Position d n) (lbl : Block d ν → Fin 3) : ℝ :=
    1 - D_obs y lbl / (ε / 8) ^ 2 - (Cap + 1) * (((torVisWall lbl R_w N).card : ℝ) / (ν : ℝ) ^ d) / (ε / 8)
  have hbm_mk (lbl : Block d ν → Fin 3) : BM (fun y => markov_fn y lbl) := by
    unfold markov_fn
    exact ((BM.const 1).sub (((hbm_D lbl).mul (BM.const (((ε / 8) ^ 2)⁻¹))).congr fun _ => by simp [div_eq_mul_inv])).sub
      (BM.const _)
  have hEmk_ge : (1 / 2 : ℝ) ≤ labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ markov_fn := by
    have hrew : markov_fn = fun y lbl => 1 - ((ε / 8) ^ 2)⁻¹ * D_obs y lbl -
        ((Cap + 1) / (ε / 8) * ((ν : ℝ) ^ d)⁻¹) * ((torVisWall lbl R_w N).card : ℝ) := by
      funext y lbl; unfold markov_fn; ring
    rw [hrew, labelMean_sub hψ hζ u
      (fun lbl => (BM.const 1).sub ((BM.const _).mul (hbm_D lbl)))
      (fun lbl => (BM.const _).mul (BM.const _)),
      labelMean_sub hψ hζ u (fun _ => BM.const 1) (fun lbl => (BM.const _).mul (hbm_D lbl)),
      labelMean_const, labelMean_const_mul, labelMean_const_mul]
    have h1 : ((ε / 8) ^ 2)⁻¹ * labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ D_obs ≤ 1 / 4 := by
      rw [inv_mul_le_iff₀ (by positivity : 0 < (ε / 8) ^ 2)]; linarith
    have h2 : (Cap + 1) / (ε / 8) * ((ν : ℝ) ^ d)⁻¹ * W ≤ 1 / 4 := by
      have heq : (Cap + 1) / (ε / 8) * ((ν : ℝ) ^ d)⁻¹ * W = (W / (ν : ℝ) ^ d) / (ε / (8 * (Cap + 1))) := by
        field_simp [hε.ne', hCap_pos.ne', hνd_pos.ne']
      rw [heq, div_le_iff₀ (by positivity)]
      exact hW_small
    change 1 / 2 ≤ 1 - ((ε / 8) ^ 2)⁻¹ * labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ D_obs -
      (Cap + 1) / (ε / 8) * ((ν : ℝ) ^ d)⁻¹ * W
    linarith
  -- Key deterministic claim on Good (y, lbl) for separated y in cube:
  have hgood_bounds (y : Position d n) (hy_sep : separated y) (hy_cube : ∀ k, y k ∈ cube d ((ν : ℝ) * h))
      (lbl : Block d ν → Fin 3) (hG : Good y lbl) :
      let P := buildPartition hd lbl hRw N cutD
      let Γ := torVisWall lbl R_w N
      (ε / (2 * (r - l)) ≤ ((P.A1 \ Γ).card : ℝ) / (ν : ℝ) ^ d) ∧
      (ε / (2 * (r - l)) ≤ ((P.A2 \ Γ).card : ℝ) / (ν : ℝ) ^ d) ∧
      (ε ^ 2 / (4 * (d : ℝ) * (r - l) ^ 2) * (ν : ℝ) ^ (d - 1) ≤ (Γ.card : ℝ)) := by
    intro P Γ
    have hdisj := buildPartition_disjoint hd lbl hRw N cutD
    have hA0_sub : P.A0 ⊆ Γ := fun b hb => by
      by_contra hnot
      have hspec := (tor_domain_types hd lbl hRw N).2.choose_spec
      have h12 : torType hd lbl hRw N b = 1 ∨ torType hd lbl hRw N b = 2 := by
        rw [torType_eq_choose hd lbl hRw N hnot]; exact hspec.1 b hnot
      simp only [P, buildPartition, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_filter, not_or] at hb
      rcases h12 with h1' | h2'
      · exact hb.1.1 ⟨hnot, h1'⟩
      · exact hb.2.1 ⟨hnot, h2'⟩
    -- Partition univ into (A1 \ Γ), (A2 \ Γ), Γ!
    have hpart_disj1 : Disjoint (P.A1 \ Γ) (P.A2 \ Γ) := hdisj.2.2.1.mono Finset.sdiff_subset Finset.sdiff_subset
    have hpart_disj2 : Disjoint ((P.A1 \ Γ) ∪ (P.A2 \ Γ)) Γ :=
      Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint, Finset.sdiff_disjoint⟩
    have hpart_cov : (P.A1 \ Γ) ∪ (P.A2 \ Γ) ∪ Γ = Finset.univ := by
      ext b; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true]
      by_cases hbΓ : b ∈ Γ
      · exact Or.inr hbΓ
      · have hmem : b ∈ P.A0 ∪ P.A1 ∪ P.A2 := by rw [hdisj.2.2.2]; exact Finset.mem_univ b
        simp only [Finset.mem_union] at hmem
        rcases hmem with (h0 | h1) | h2
        · exact absurd (hA0_sub h0) hbΓ
        · exact Or.inl (Or.inl ⟨h1, hbΓ⟩)
        · exact Or.inl (Or.inr ⟨h2, hbΓ⟩)
    -- Total density sum = n / (ν * h)^d!
    have htot_den : (∑ b : Block d ν, torDensity h b y) / (ν : ℝ) ^ d = (n : ℝ) / ((ν : ℝ) * h) ^ d := by
      have hdisj_occ : ((Finset.univ : Finset (Block d ν)) : Set (Block d ν)).PairwiseDisjoint
          (fun b => occupants h (torLift b) y) := by
        intro b₁ _ b₂ _ hne
        refine Finset.disjoint_left.mpr fun j h1 h2 => hne ?_
        have heq := ((mem_box hh0).mp (mem_selected.mp h1)).symm.trans ((mem_box hh0).mp (mem_selected.mp h2))
        funext k; have hk := congrFun heq k; simp only [torLift, Nat.cast_inj] at hk
        exact (ZMod.val_injective ν) hk
      have hunion_occ : (Finset.univ : Finset (Block d ν)).biUnion (fun b => occupants h (torLift b) y) = Finset.univ := by
        ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        refine ⟨torProj ν (idx h (y j)), mem_selected.mpr ((mem_box hh0).mpr ?_)⟩
        funext a
        have ha := hy_cube j a (mem_univ _)
        have h0 : 0 ≤ ⌊y j a / h⌋ := Int.floor_nonneg.mpr (div_nonneg ha.1.le hh0.le)
        have hlt : ⌊y j a / h⌋ < (ν : ℤ) :=
          Int.floor_lt.mpr (by rw [Int.cast_natCast, div_lt_iff₀ hh0]; exact ha.2)
        have hmod : (torProj ν (idx h (y j)) a).val = ⌊y j a / h⌋.toNat := by
          simp only [torProj, idx]
          rw [← Int.toNat_of_nonneg h0, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          exact (Int.toNat_natCast _).symm
        simp only [torLift, idx, hmod]; exact (Int.toNat_of_nonneg h0).symm
      have hcard : (∑ b : Block d ν, ((occupants h (torLift b) y).card : ℝ)) = (n : ℝ) := by
        exact_mod_cast (by rw [← Finset.card_biUnion hdisj_occ, hunion_occ, Finset.card_univ, Fintype.card_fin])
      unfold torDensity number; rw [← Finset.sum_div, hcard, div_div, mul_pow, mul_comm (h ^ d)]
    let x₁ : ℝ := ((P.A1 \ Γ).card : ℝ) / (ν : ℝ) ^ d
    let x₂ : ℝ := ((P.A2 \ Γ).card : ℝ) / (ν : ℝ) ^ d
    let x₀ : ℝ := (Γ.card : ℝ) / (ν : ℝ) ^ d
    have hx_sum : x₁ + x₂ + x₀ = 1 := by
      unfold x₁ x₂ x₀; rw [← add_div, ← add_div, div_eq_one_iff_eq hνd_pos.ne']
      have hcard : (P.A1 \ Γ).card + (P.A2 \ Γ).card + Γ.card = ν ^ d := by
        rw [← Finset.card_union_of_disjoint hpart_disj1, ← Finset.card_union_of_disjoint hpart_disj2,
          hpart_cov, Finset.card_univ, Fintype.card_pi]; simp [ZMod.card]
      exact_mod_cast hcard
    -- Bound |n / (ν h)^d - (l * x₁ + r * x₂)| ≤ ε / 4!
    have hdiff_eq : (n : ℝ) / ((ν : ℝ) * h) ^ d - (l * x₁ + r * x₂) =
        ((∑ b ∈ P.A1 \ Γ, (torDensity h b y - l)) + (∑ b ∈ P.A2 \ Γ, (torDensity h b y - r)) +
          ∑ b ∈ Γ, torDensity h b y) / (ν : ℝ) ^ d := by
      rw [← htot_den]
      have hsp : ∑ b : Block d ν, torDensity h b y =
          (∑ b ∈ P.A1 \ Γ, torDensity h b y) + (∑ b ∈ P.A2 \ Γ, torDensity h b y) + (∑ b ∈ Γ, torDensity h b y) := by
        rw [← hpart_cov, Finset.sum_union hpart_disj2, Finset.sum_union hpart_disj1]
      rw [hsp]; simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      unfold x₁ x₂; field_simp [hνd_pos.ne']; ring
    -- Cauchy-Schwarz on (∑_{A1 \ Γ} (u_b - l) + ∑_{A2 \ Γ} (u_b - r))^2 ≤ ν^d * (∑_{A1} (u_b - l)^2 + ∑_{A2} (u_b - r)^2)!
    have hcs_dev : |((∑ b ∈ P.A1 \ Γ, (torDensity h b y - l)) + (∑ b ∈ P.A2 \ Γ, (torDensity h b y - r))) / (ν : ℝ) ^ d| ≤ ε / 8 := by
      let f_dev (b : Block d ν) : ℝ :=
        if b ∈ P.A1 \ Γ then torDensity h b y - l else if b ∈ P.A2 \ Γ then torDensity h b y - r else 0
      have hsum_f : ∑ b : Block d ν, f_dev b =
          (∑ b ∈ P.A1 \ Γ, (torDensity h b y - l)) + (∑ b ∈ P.A2 \ Γ, (torDensity h b y - r)) := by
        rw [← hpart_cov, Finset.sum_union hpart_disj2, Finset.sum_union hpart_disj1]
        have h1 : ∑ b ∈ P.A1 \ Γ, f_dev b = ∑ b ∈ P.A1 \ Γ, (torDensity h b y - l) :=
          Finset.sum_congr rfl fun b hb => by dsimp only [f_dev]; rw [ite_eq_left hb]
        have h2 : ∑ b ∈ P.A2 \ Γ, f_dev b = ∑ b ∈ P.A2 \ Γ, (torDensity h b y - r) :=
          Finset.sum_congr rfl fun b hb => by
            have hnot1 : b ∉ P.A1 \ Γ := Finset.disjoint_right.mp hpart_disj1 hb
            dsimp only [f_dev]; rw [ite_eq_right hnot1, ite_eq_left hb]
        have h3 : ∑ b ∈ Γ, f_dev b = 0 := Finset.sum_eq_zero fun b hb => by
          have hnot1 : b ∉ P.A1 \ Γ := fun h => (Finset.mem_sdiff.mp h).2 hb
          have hnot2 : b ∉ P.A2 \ Γ := fun h => (Finset.mem_sdiff.mp h).2 hb
          dsimp only [f_dev]; rw [ite_eq_right hnot1, ite_eq_right hnot2]
        rw [h1, h2, h3, add_zero]
      have hsq_f : ∑ b : Block d ν, (f_dev b) ^ 2 ≤ (ν : ℝ) ^ d * D_obs y lbl := by
        rw [← hpart_cov, Finset.sum_union hpart_disj2, Finset.sum_union hpart_disj1]
        have h1 : ∑ b ∈ P.A1 \ Γ, (f_dev b) ^ 2 ≤ ∑ b ∈ P.A1, (torDensity h b y - l) ^ 2 := by
          have heq : ∑ b ∈ P.A1 \ Γ, (f_dev b) ^ 2 = ∑ b ∈ P.A1 \ Γ, (torDensity h b y - l) ^ 2 :=
            Finset.sum_congr rfl fun b hb => by dsimp only [f_dev]; rw [ite_eq_left hb]
          rw [heq]; exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => sq_nonneg _
        have h2 : ∑ b ∈ P.A2 \ Γ, (f_dev b) ^ 2 ≤ ∑ b ∈ P.A2, (torDensity h b y - r) ^ 2 := by
          have heq : ∑ b ∈ P.A2 \ Γ, (f_dev b) ^ 2 = ∑ b ∈ P.A2 \ Γ, (torDensity h b y - r) ^ 2 :=
            Finset.sum_congr rfl fun b hb => by
              have hnot1 : b ∉ P.A1 \ Γ := Finset.disjoint_right.mp hpart_disj1 hb
              dsimp only [f_dev]; rw [ite_eq_right hnot1, ite_eq_left hb]
          rw [heq]; exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => sq_nonneg _
        have h3 : ∑ b ∈ Γ, (f_dev b) ^ 2 = 0 := Finset.sum_eq_zero fun b hb => by
          have hnot1 : b ∉ P.A1 \ Γ := fun h => (Finset.mem_sdiff.mp h).2 hb
          have hnot2 : b ∉ P.A2 \ Γ := fun h => (Finset.mem_sdiff.mp h).2 hb
          dsimp only [f_dev]; rw [ite_eq_right hnot1, ite_eq_right hnot2]; norm_num
        have hcancel : (ν : ℝ) ^ d * D_obs y lbl =
            (∑ b ∈ P.A1, (torDensity h b y - l) ^ 2) + (∑ b ∈ P.A2, (torDensity h b y - r) ^ 2) := by
          unfold D_obs; exact mul_div_cancel₀ _ hνd_pos.ne'
        linarith
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Block d ν)) (fun _ => (1 : ℝ)) f_dev
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_pi, ZMod.card,
        Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow] at hcs
      rw [hsum_f] at hcs
      have hsq_le : (((∑ b ∈ P.A1 \ Γ, (torDensity h b y - l)) + (∑ b ∈ P.A2 \ Γ, (torDensity h b y - r))) / (ν : ℝ) ^ d) ^ 2 ≤
          (ε / 8) ^ 2 := by
        rw [div_pow, div_le_iff₀ (pow_pos hνd_pos 2)]
        calc ((∑ b ∈ P.A1 \ Γ, (torDensity h b y - l)) + (∑ b ∈ P.A2 \ Γ, (torDensity h b y - r))) ^ 2
            ≤ (ν : ℝ) ^ d * ((ν : ℝ) ^ d * D_obs y lbl) := hcs.trans (mul_le_mul_of_nonneg_left hsq_f hνd_pos.le)
          _ ≤ (ν : ℝ) ^ d * ((ν : ℝ) ^ d * (ε / 8) ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG.1 hνd_pos.le) hνd_pos.le
          _ = (ε / 8) ^ 2 * ((ν : ℝ) ^ d) ^ 2 := by ring
      exact abs_le_of_sq_le_sq hsq_le (by positivity)
    have hΓ_dev : |(∑ b ∈ Γ, torDensity h b y) / (ν : ℝ) ^ d| ≤ M₀ * x₀ := by
      have hnn : 0 ≤ ∑ b ∈ Γ, torDensity h b y := Finset.sum_nonneg fun b _ => div_nonneg (Nat.cast_nonneg _) hhd_pos.le
      rw [abs_of_nonneg (div_nonneg hnn hνd_pos.le)]
      have hle : ∑ b ∈ Γ, torDensity h b y ≤ M₀ * (Γ.card : ℝ) := by
        calc ∑ b ∈ Γ, torDensity h b y ≤ ∑ _b ∈ Γ, M₀ := Finset.sum_le_sum fun b _ => by
              unfold torDensity M₀; rw [div_le_iff₀ hhd_pos]
              have hocc : ((occupants h (torLift b) y).card : ℝ) ≤ cellCount d h :=
                card_le_cellCount hy_sep _ (fun a => h * ((torLift b a : ℤ) : ℝ)) hh0.le fun i hi a => by
                  have := (mem_selected.mp hi) a (mem_univ _); exact ⟨this.1, this.2.le⟩
              have hc1 : cellCount d h ≤ ((d : ℝ) + 3) ^ d * h ^ d := by
                unfold cellCount; rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) d
              exact hocc.trans hc1
          _ = M₀ * (Γ.card : ℝ) := by simp [mul_comm]
      unfold x₀; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hle hνd_pos.le
    have htot_diff : |(n : ℝ) / ((ν : ℝ) * h) ^ d - (l * x₁ + r * x₂)| ≤ ε / 8 + M₀ * x₀ := by
      rw [hdiff_eq, add_div]
      exact (abs_add_le _ _).trans (add_le_add hcs_dev hΓ_dev)
    have hx₀_nn : 0 ≤ x₀ := div_nonneg (Nat.cast_nonneg _) hνd_pos.le
    have hM0_x₀ : M₀ * x₀ + max |l| |r| * x₀ ≤ ε / 8 := by
      have h1 : (Cap + 1) * x₀ ≤ ε / 8 := hG.2
      unfold Cap at h1; nlinarith
    have hx₂_ge : ε / (2 * (r - l)) ≤ x₂ := by
      rw [div_le_iff₀ (by linarith : 0 < 2 * (r - l))]
      have h1 := (abs_le.mp hn_close).1
      have h2 := (abs_le.mp htot_diff).2
      have h3 : -|l| * x₀ ≤ l * x₀ := mul_le_mul_of_nonneg_right (neg_abs_le l) hx₀_nn
      have h4 : |l| * x₀ ≤ max |l| |r| * x₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) hx₀_nn
      have hlin : x₂ * (r - l) = (l * x₁ + r * x₂) - l * (1 - x₀) := by rw [← hx_sum]; ring
      linarith
    have hx₁_ge : ε / (2 * (r - l)) ≤ x₁ := by
      rw [div_le_iff₀ (by linarith : 0 < 2 * (r - l))]
      have h1 := (abs_le.mp hn_close).2
      have h2 := (abs_le.mp htot_diff).1
      have h3 : r * x₀ ≤ |r| * x₀ := mul_le_mul_of_nonneg_right (le_abs_self r) hx₀_nn
      have h4 : |r| * x₀ ≤ max |l| |r| * x₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hx₀_nn
      have hlin : x₁ * (r - l) = r * (1 - x₀) - (l * x₁ + r * x₂) := by rw [← hx_sum]; ring
      linarith
    have hiso := partition_isoperimetry hd lbl hRw N cutD hν2
    have hΓ_ge : ε ^ 2 / (4 * (d : ℝ) * (r - l) ^ 2) * (ν : ℝ) ^ (d - 1) ≤ (Γ.card : ℝ) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have hprod : (ε / (2 * (r - l))) * (ε / (2 * (r - l))) * ((ν : ℝ) ^ d) ^ 2 ≤
          ((P.A1 \ Γ).card : ℝ) * ((P.A2 \ Γ).card : ℝ) := by
        have h1 : (ε / (2 * (r - l))) * (ν : ℝ) ^ d ≤ ((P.A1 \ Γ).card : ℝ) := (le_div_iff₀ hνd_pos).mp hx₁_ge
        have h2 : (ε / (2 * (r - l))) * (ν : ℝ) ^ d ≤ ((P.A2 \ Γ).card : ℝ) := (le_div_iff₀ hνd_pos).mp hx₂_ge
        have hm := mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)
        linarith
      have hstep := hprod.trans hiso
      have hpow : ((ν : ℝ) ^ d) ^ 2 = (ν : ℝ) ^ (d - 1) * (ν : ℝ) ^ (d + 1) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [hpow] at hstep
      have hden : (0 : ℝ) < (d : ℝ) * (ν : ℝ) ^ (d + 1) := by positivity
      have hdiv := (div_le_iff₀ hden).mpr (show (ε / (2 * (r - l))) * (ε / (2 * (r - l))) *
          ((ν : ℝ) ^ (d - 1) * (ν : ℝ) ^ (d + 1)) ≤ (Γ.card : ℝ) * ((d : ℝ) * (ν : ℝ) ^ (d + 1)) by linarith)
      refine (le_of_eq ?_).trans hdiv
      have hrl : r - l ≠ 0 := by linarith
      field_simp [hd_pos.ne', hrl, hν_pos.ne']
      ring
    exact ⟨hx₁_ge, hx₂_ge, hΓ_ge⟩
  -- Multiply pointwise by markov_fn (≤ 1 on Good, ≤ 0 on ¬Good) and integrate!
  have hmk_le_1 (y : Position d n) (lbl : Block d ν → Fin 3) : markov_fn y lbl ≤ 1 := by
    unfold markov_fn
    have h1 : 0 ≤ D_obs y lbl / (ε / 8) ^ 2 := div_nonneg
      (div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hνd_pos.le)
      (sq_nonneg _)
    have h2 : 0 ≤ (Cap + 1) * (((torVisWall lbl R_w N).card : ℝ) / (ν : ℝ) ^ d) / (ε / 8) := by positivity
    linarith
  have hmk_nonpos (y : Position d n) (lbl : Block d ν → Fin 3) (hnot : ¬ Good y lbl) : markov_fn y lbl ≤ 0 := by
    unfold Good at hnot; push Not at hnot
    unfold markov_fn
    have h1 : 0 ≤ D_obs y lbl / (ε / 8) ^ 2 := div_nonneg
      (div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hνd_pos.le)
      (sq_nonneg _)
    have h2 : 0 ≤ (Cap + 1) * (((torVisWall lbl R_w N).card : ℝ) / (ν : ℝ) ^ d) / (ε / 8) := by positivity
    by_cases hD1 : (ε / 8) ^ 2 < D_obs y lbl
    · have : 1 ≤ D_obs y lbl / (ε / 8) ^ 2 := (one_le_div (by positivity)).mpr hD1.le
      linarith
    · push Not at hD1
      have hG2 := hnot hD1
      have : 1 ≤ (Cap + 1) * (((torVisWall lbl R_w N).card : ℝ) / (ν : ℝ) ^ d) / (ε / 8) :=
        (one_le_div (by positivity)).mpr hG2.le
      linarith
  have hmk_mul (c_val : ℝ) (hc_nn : 0 ≤ c_val) (F : Position d n → (Block d ν → Fin 3) → ℝ)
      (hF_bm : ∀ lbl, BM (fun y => F y lbl))
      (hF_nn : ∀ y lbl, 0 ≤ F y lbl)
      (hF_good : ∀ y, separated y → (∀ k, y k ∈ cube d ((ν : ℝ) * h)) → ∀ lbl, Good y lbl → c_val ≤ F y lbl) :
      c_val / 2 ≤ labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ F := by
    have h1 := labelMean_mono_ae (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) hψ hζ u
      (fun lbl => (BM.const c_val).mul (hbm_mk lbl)) hF_bm
      fun y hy_sep hy_cube lbl => by
        by_cases hG : Good y lbl
        · exact (mul_le_of_le_one_right hc_nn (hmk_le_1 y lbl)).trans (hF_good y hy_sep hy_cube lbl hG)
        · exact (mul_nonpos_of_nonneg_of_nonpos hc_nn (hmk_nonpos y lbl hG)).trans (hF_nn y lbl)
    rw [labelMean_const_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_left hEmk_ge hc_nn]
  -- Extract θ₁, θ₂, and W bounds!
  have hθ_eq (sel : TorPartition d ν → Finset (Block d ν)) :
      (∑ P_part : TorPartition d ν, measProb u Q P_part * ((sel P_part).card : ℝ)) / (ν : ℝ) ^ d =
      labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
        (fun _ lbl => (((sel (buildPartition hd lbl hRw N cutD)).card : ℝ) / (ν : ℝ) ^ d)) := by
    have h1 := expected_partition_eq_labelMean hd u hRw N cutD hQ
      (fun P _ => ((sel P).card : ℝ) / (ν : ℝ) ^ d) (fun P => BM.const _)
    rw [← h1, Finset.sum_div]
    refine Finset.sum_congr rfl fun P _ => ?_
    rcases (measProb_nonneg hQ P).eq_or_lt with hz0 | hz
    · rw [← hz0]; ring
    · rw [measMean_const hz]; ring
  have hrl_ne : r - l ≠ 0 := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [hθ_eq TorPartition.A1]
    have h := hmk_mul (ε / (2 * (r - l))) (by positivity)
      (fun _ lbl => (((buildPartition hd lbl hRw N cutD).A1.card : ℝ) / (ν : ℝ) ^ d))
      (fun _ => BM.const _) (fun _ _ => by positivity)
      fun y hs hc lbl hG => (hgood_bounds y hs hc lbl hG).1.trans
        (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset) hνd_pos.le)
    have heq : (ε / (2 * (r - l))) / 2 = ε / (4 * (r - l)) := by field_simp [hrl_ne]; ring
    linarith
  · rw [hθ_eq TorPartition.A2]
    have h := hmk_mul (ε / (2 * (r - l))) (by positivity)
      (fun _ lbl => (((buildPartition hd lbl hRw N cutD).A2.card : ℝ) / (ν : ℝ) ^ d))
      (fun _ => BM.const _) (fun _ _ => by positivity)
      fun y hs hc lbl hG => (hgood_bounds y hs hc lbl hG).2.1.trans
        (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset) hνd_pos.le)
    have heq : (ε / (2 * (r - l))) / 2 = ε / (4 * (r - l)) := by field_simp [hrl_ne]; ring
    linarith
  · have h := hmk_mul (ε ^ 2 / (4 * (d : ℝ) * (r - l) ^ 2) * (ν : ℝ) ^ (d - 1)) (by positivity)
      (fun _ lbl => ((torVisWall lbl R_w N).card : ℝ))
      (fun _ => BM.const _) (fun _ _ => Nat.cast_nonneg _)
      fun y hs hc lbl hG => (hgood_bounds y hs hc lbl hG).2.2
    have heq : (ε ^ 2 / (4 * (d : ℝ) * (r - l) ^ 2) * (ν : ℝ) ^ (d - 1)) / 2 =
        ε ^ 2 / (8 * (d : ℝ) * (r - l) ^ 2) * (ν : ℝ) ^ (d - 1) := by field_simp [hd_pos.ne', hrl_ne]; ring
    unfold W; linarith

/-! ## Step 3: Modular helpers for Proposition 6.1 (`forbidden_slopes_of_system`) -/

/-- Variance bound at threshold `N_th` when all scales `1 ≤ k < N_th` satisfy the exponential decay
`σ k < exp(-(κ * h^d / 2) * k)`. Used in both Case A and Case B. -/
private lemma gap_var_of_thresh [NeZero ν] (hd : 2 ≤ d)
    (g : Gas d) {β γ h δ R_sm l r ζ c b_cn B D Kb κ Cap C₂ ε_W_targ ε₂_targ : ℝ} {ψ : ℝ → ℝ}
    {R_w J N_th cutD : ℕ}
    (hψ : IsCutoff ψ) (hβ_pos : 0 < β) (hγ : 0 < γ) (hh_r5 : g.r + 5 ≤ h) (hγh : γ * h = δ)
    (hR_2h : 2 * h ≤ R_sm) (hlr : l < r) (hζ : ζ = (r - l) / 16)
    (hc : 0 < c) (hbcn : 0 < b_cn) (hB_nn : 0 ≤ B) (hKb : ∀ s, |deriv bump1D s| ≤ Kb)
    (hRw_1 : 1 ≤ R_w) (hRw2 : 2 ≤ R_w) (hRν : R_w ≤ ν) (hcutR : cutD ≤ R_w)
    (h2R : 2 * R_sm < (ν : ℝ) * h) (hRJ : R_sm / h ≤ (J : ℝ)) (hν_D0 : 2 * D0 δ + 2 < ν)
    (hsm_cl : ((radiusSet d 1).card : ℝ) * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d * (h / R_sm) ≤ ζ)
    (hpatch_β : ∀ x x' : Site d, Near J x x' →
      ∃ (K : Finset (Site d)) (lam : ℝ),
        0 ≤ lam ∧ b_cn ≤ lam * K.card ∧
        K ⊆ Walls.cube x (D0 δ) ∧ K ⊆ Walls.cube x' (D0 δ) ∧
        ∀ w ∈ K, lam ≤ h ^ d * linkFactor g β γ h (w - x) ∧
          lam ≤ h ^ d * linkFactor g β γ h (w - x'))
    (u : Canonical g (cube d ((ν : ℝ) * h)) n)
    (hQ : ∀ P_part, Outcome (torPartProb (ν := ν) (n := n) hd ψ B ζ l r R_sm h hRw_1 N_th cutD P_part) D)
    (hCap_eq : Cap = ((d : ℝ) + 3) ^ d + max |l| |r|)
    (hC2_eq : C₂ = max (1 / c) (8 * Cap ^ 2 / (b_cn * ζ ^ 2)))
    (hC2_pos : 0 < C₂)
    (hκhd_ha : (d : ℝ) + (d : ℝ) * Real.log 5 + 2 ≤ κ * h ^ d / 2)
    (hE_pay_le : labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
      (fun y _ => ∑ b : Block d ν, torPay g β γ h l r c (fun a => torDensity h a y) b) ≤
      ε_W_targ * (ν : ℝ) ^ d)
    (hEw1 : ε_W_targ ≤ ε₂_targ / (6 * C₂))
    (hhid_bound : Cap ^ 2 * (2 * (5 : ℝ) ^ d * Real.exp ((d : ℝ) - κ * h ^ d / 2)) ≤ ε₂_targ / 3)
    (hB_glob : Cap ^ 2 * Real.exp (-B / 2) ≤ ε₂_targ / 3)
    (hN_lt : ∀ k ∈ Finset.Icc 1 (N_th - 1),
      labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
        (fun _ lbl => ((torVisWall lbl R_w k).card : ℝ)) / (ν : ℝ) ^ d <
      Real.exp (-(κ * h ^ d / 2) * (k : ℝ))) :
    let Q := torPartProb (ν := ν) (n := n) hd ψ B ζ l r R_sm h hRw_1 N_th cutD
    (∑ P_part : TorPartition d ν, measProb u Q P_part *
      ∑ b ∈ P_part.A1, measMean u Q P_part (fun y => (torDensity h b y - l) ^ 2) ≤ ε₂_targ * (ν : ℝ) ^ d) ∧
    (∑ P_part : TorPartition d ν, measProb u Q P_part *
      ∑ b ∈ P_part.A2, measMean u Q P_part (fun y => (torDensity h b y - r) ^ 2) ≤ ε₂_targ * (ν : ℝ) ^ d) := by
  classical
  intro Q
  have hζ0 : 0 < ζ := by linarith
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (NeZero.pos ν)
  have hνd_pos : (0 : ℝ) < (ν : ℝ) ^ d := pow_pos hν_pos d
  have hE_hid_le : labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
      (fun _ lbl => ((torHidden lbl R_w N_th).card : ℝ)) ≤
      (2 * (5 : ℝ) ^ d * Real.exp ((d : ℝ) - κ * h ^ d / 2)) * (ν : ℝ) ^ d := by
    have h1 := labelMean_mono_ae (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) hψ hζ0 u
      (fun lbl => BM.const ((torHidden lbl R_w N_th).card : ℝ))
      (fun lbl => BM.sum (Finset.Icc 2 N_th) fun k _ =>
        BM.const (((2 * k + 1 : ℕ) : ℝ) ^ d * ((torVisWall lbl R_w (k - 1)).card : ℝ)))
      fun _ _ _ lbl => by exact_mod_cast tor_hidden_card_le (by omega) lbl hRw2 N_th
    have hsum_lm := labelMean_finset_sum (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) hψ hζ0 u
      (Finset.Icc 2 N_th) (fun k _ lbl => ((2 * k + 1 : ℕ) : ℝ) ^ d * ((torVisWall lbl R_w (k - 1)).card : ℝ))
      (fun _ _ _ => BM.const _)
    rw [hsum_lm] at h1
    have h2 : ∑ k ∈ Finset.Icc 2 N_th, labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
        (fun _ lbl => ((2 * k + 1 : ℕ) : ℝ) ^ d * ((torVisWall lbl R_w (k - 1)).card : ℝ)) ≤
        (∑ k ∈ Finset.Icc 2 N_th, ((2 * k + 1 : ℕ) : ℝ) ^ d * Real.exp (-(κ * h ^ d / 2) * ((k - 1 : ℕ) : ℝ))) * (ν : ℝ) ^ d := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [labelMean_const_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hkm : k - 1 ∈ Finset.Icc 1 (N_th - 1) := Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega)
      exact (div_le_iff₀ hνd_pos).mp (hN_lt (k - 1) hkm).le
    have h3 := hidden_exp_sum_le d hκhd_ha N_th
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 hνd_pos.le))
  obtain ⟨hv1, hv2⟩ := phase_var_bound hd g hψ hβ_pos hγ hh_r5 hγh hR_2h hlr hζ hc hbcn hB_nn hKb
    hRw_1 hRν hcutR h2R hRJ hν_D0 hsm_cl hpatch_β u hQ
  rw [← hCap_eq, ← hC2_eq] at hv1 hv2
  have h1 : 2 * C₂ * ε_W_targ ≤ ε₂_targ / 3 := by
    have := (le_div_iff₀ (by positivity : 0 < 6 * C₂)).mp hEw1; linarith
  have htot_ε2 : 2 * C₂ * (ε_W_targ * (ν : ℝ) ^ d) +
      Cap ^ 2 * ((2 * (5 : ℝ) ^ d * Real.exp ((d : ℝ) - κ * h ^ d / 2)) * (ν : ℝ) ^ d) +
      Cap ^ 2 * (ν : ℝ) ^ d * Real.exp (-B / 2) ≤ ε₂_targ * (ν : ℝ) ^ d := by
    nlinarith [mul_le_mul_of_nonneg_right h1 hνd_pos.le,
      mul_le_mul_of_nonneg_right hhid_bound hνd_pos.le,
      mul_le_mul_of_nonneg_right hB_glob hνd_pos.le]
  refine ⟨hv1.trans ?_, hv2.trans ?_⟩ <;>
  · have ha := mul_le_mul_of_nonneg_left hE_pay_le (by positivity : 0 ≤ 2 * C₂)
    have hb := mul_le_mul_of_nonneg_left hE_hid_le (sq_nonneg Cap)
    linarith

/-- In Case A, combining the deep-wall payment lower bound with `hE_pay_le` and `htail_f_le`
shows the expected visible-wall density `W / ν^d` is small enough for Markov + isoperimetry. -/
private lemma gap_caseA_wall_small [NeZero ν] (hd : 2 ≤ d)
    (g : Gas d) {β γ h δ R_sm l r ζ c b_cn c_mid Cap b_deep r_lip B η ε ε_W_targ Kb : ℝ} {ψ : ℝ → ℝ}
    {M D0_n J s_lip N_th : ℕ}
    (hψ : IsCutoff ψ) (hβ_pos : 0 < β) (hγ : 0 < γ) (hh_r5 : g.r + 5 ≤ h)
    (hγh1 : γ * h ≤ 1) (hγh : γ * h = δ) (hR_2h : 2 * h ≤ R_sm)
    (hlr : l < r) (hζ : ζ = (r - l) / 16)
    (hc : 0 < c) (hbcn : 0 < b_cn) (hcmid : 0 < c_mid) (hcmid_eq : c_mid = min (c * (ζ / 4) ^ 2) (b_cn * (ζ / 2) ^ 2 / 8))
    (hbdeep : 0 < b_deep) (hbdeep_eq : b_deep = (c_mid / 2) * (r_lip / 16 : ℝ) ^ d)
    (hB_nn : 0 ≤ B) (hη_pos : 0 < η) (hKb : ∀ s, |deriv bump1D s| ≤ Kb)
    (hM : 1 ≤ M) (hD0_1 : 1 ≤ D0_n) (hR_range : ⌈1 / (γ * h)⌉₊ + 2 ≤ D0_n)
    (hRJ : R_sm / h ≤ (J : ℝ)) (hs1 : 1 ≤ s_lip) (hsJ : s_lip + J ≤ D0_n)
    (hν_big : 2 * ((5 * M + 2) * D0_n + D0_n) + 4 < ν) (hNν : 2 * N_th + 2 < ν)
    (h2R_lip : 8 * R_sm + 4 * ((s_lip : ℝ) + 4) * h < (ν : ℝ) * h)
    (hsm_lip_h : 2 * ((radiusSet d 1).card : ℝ) * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d *
      ((2 + (s_lip : ℝ)) * h / R_sm) ≤ ζ / 8)
    (hpatch_β : ∀ x x' : Site d, Near J x x' →
      ∃ (K : Finset (Site d)) (lam : ℝ),
        0 ≤ lam ∧ b_cn ≤ lam * K.card ∧
        K ⊆ Walls.cube x (D0 δ) ∧ K ⊆ Walls.cube x' (D0 δ) ∧
        ∀ w ∈ K, lam ≤ h ^ d * linkFactor g β γ h (w - x) ∧
          lam ≤ h ^ d * linkFactor g β γ h (w - x'))
    (hratio_δ : (r_lip / (16 * (M : ℝ))) ^ d * (c_mid / 2) ≤
      (c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d / ((2 * ((5 * M + 2) * D0_n + D0_n) + 1 : ℕ) : ℝ) ^ d)
    (hη_deep : (c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d * η ≤ b_deep / (4 * (M : ℝ) ^ d))
    (u : Canonical g (cube d ((ν : ℝ) * h)) n)
    (hE_pay_le : labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
      (fun y _ => ∑ b : Block d ν, torPay g β γ h l r c (fun a => torDensity h a y) b) ≤
      ε_W_targ * (ν : ℝ) ^ d)
    (hEw2 : ε_W_targ ≤ (b_deep / (2 * (M : ℝ) ^ d)) * ((1 / 4) * (ε / (8 * (Cap + 1)))))
    (htail_f_le : (ν : ℝ) ^ d * ∑ k ∈ Finset.Icc (N_th + 1) (ν ^ d),
        ((9 : ℝ) ^ d) ^ k * (((2 * ((5 * M + 2) * D0_n) + 1 : ℕ) : ℝ) ^ d * (k : ℝ)) *
          ((2 : ℝ) ^ ((2 * ((5 * M + 2) * D0_n) + 1) ^ d)) ^ k * Real.exp (-(η * B / 4) * (k : ℝ)) ≤
      (η / 2) * labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
        (fun _ lbl => ((torVisWall lbl ((5 * M + 2) * D0_n) N_th).card : ℝ))) :
    labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
      (fun _ lbl => ((torVisWall lbl ((5 * M + 2) * D0_n) N_th).card : ℝ)) / (ν : ℝ) ^ d ≤
    (1 / 4) * (ε / (8 * (Cap + 1))) := by
  classical
  let R_w : ℕ := (5 * M + 2) * D0_n
  have hRw_1 : 1 ≤ R_w := Nat.mul_pos (by omega) (by omega)
  have hr0 : 0 ≤ g.r := zero_le_one.trans g.short.one_le
  have hh0 : 0 < h := by linarith
  have hζ0 : 0 < ζ := by linarith
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (NeZero.pos ν)
  have hνd_pos : (0 : ℝ) < (ν : ℝ) ^ d := pow_pos hν_pos d
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  let W : ℝ := labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
    (fun _ lbl => ((torVisWall lbl R_w N_th).card : ℝ))
  have hW_nn : 0 ≤ W := by
    unfold W labelMean
    refine Finset.sum_nonneg fun i _ => mul_nonneg (u.nonneg i) (Finset.sum_nonneg fun σ _ =>
      integral_nonneg fun y => mul_nonneg (Finset.sum_nonneg fun lbl _ =>
        mul_nonneg (Finset.prod_nonneg fun _ _ => (labelProb_pos _ _ _ _ _ _ _).le) (Nat.cast_nonneg _)) (sq_nonneg _))
  let C_f_deep : ℝ := (c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d
  let tail_f : ℝ := (ν : ℝ) ^ d * ∑ k ∈ Finset.Icc (N_th + 1) (ν ^ d),
    ((9 : ℝ) ^ d) ^ k * (((2 * R_w + 1 : ℕ) : ℝ) ^ d * (k : ℝ)) *
      ((2 : ℝ) ^ ((2 * R_w + 1) ^ d)) ^ k * Real.exp (-(η * B / 4) * (k : ℝ))
  have hbm_td (b : Block d ν) := torDensity_bm (ν := ν) (n := n) h b
  have hbm_pay (b : Block d ν) : BM (fun y : Position d n => torPay g β γ h l r c (fun a => torDensity h a y) b) := by
    unfold torPay
    have hmin : BM (fun y : Position d n => min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) := by
      have h1' : BM (fun y : Position d n => (torDensity h b y - l) ^ 2) := by
        simpa only [sq] using ((hbm_td b).sub (BM.const l)).mul ((hbm_td b).sub (BM.const l))
      have h2' : BM (fun y : Position d n => (torDensity h b y - r) ^ 2) := by
        simpa only [sq] using ((hbm_td b).sub (BM.const r)).mul ((hbm_td b).sub (BM.const r))
      obtain ⟨hm1', C1, hC1⟩ := h1'; obtain ⟨hm2', C2, hC2⟩ := h2'
      refine ⟨hm1'.min hm2', max C1 C2, fun y => ?_⟩
      rcases le_total ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2) with hle | hle
      · rw [min_eq_left hle]; exact (hC1 y).trans (le_max_left _ _)
      · rw [min_eq_right hle]; exact (hC2 y).trans (le_max_right _ _)
    refine ((BM.const c).mul hmin).add ((BM.const (1 / 4 : ℝ)).mul (BM.sum Finset.univ fun k _ =>
      (BM.const (h ^ d * torLowKac g β γ h k)).mul ?_))
    simpa only [sq] using ((hbm_td b).sub (hbm_td (b + k))).mul ((hbm_td b).sub (hbm_td (b + k)))
  have hbm_fΓ (lbl : Block d ν → Fin 3) :
      BM (fun y : Position d n => ((Finset.univ.filter fun b : Block d ν =>
        (∃ c_b ∈ torVisWall lbl R_w N_th, torDist b c_b ≤ R_w) ∧
          IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b)).card : ℝ)) := by
    have heq : (fun y : Position d n => ((Finset.univ.filter fun b : Block d ν =>
        (∃ c_b ∈ torVisWall lbl R_w N_th, torDist b c_b ≤ R_w) ∧
          IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b)).card : ℝ)) =
        fun y => ∑ b : Block d ν, if (∃ c_b ∈ torVisWall lbl R_w N_th, torDist b c_b ≤ R_w) ∧
          IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b) then (1 : ℝ) else 0 := by
      funext y; simp [Finset.sum_ite]
    rw [heq]; refine BM.sum Finset.univ fun b _ =>
      ⟨Measurable.ite ?_ measurable_const measurable_const, 1, fun _ => by split_ifs <;> norm_num⟩
    have hcont : Continuous (fun y : Position d n => torSmooth R_sm h b y) := (torSmooth_smooth R_sm h b).continuous
    by_cases hnear : ∃ c_b ∈ torVisWall lbl R_w N_th, torDist b c_b ≤ R_w
    · have hlbl : lbl b = 0 ∨ lbl b = 1 ∨ lbl b = 2 := by omega
      rcases hlbl with h0 | h1 | h2
      · have hset : {a : Position d n | (∃ c_b ∈ torVisWall lbl R_w N_th, torDist b c_b ≤ R_w) ∧
            IsFalseLabel ζ l r (torSmooth R_sm h b a) (lbl b)} =
            {a : Position d n | 2 * ζ < |torSmooth R_sm h b a - l|} := by
          ext a; simp [IsFalseLabel, hnear, h0]
        rw [hset]; exact isOpen_lt continuous_const ((hcont.sub continuous_const).abs) |>.measurableSet
      · have hset : {a : Position d n | (∃ c_b ∈ torVisWall lbl R_w N_th, torDist b c_b ≤ R_w) ∧
            IsFalseLabel ζ l r (torSmooth R_sm h b a) (lbl b)} =
            {a : Position d n | 2 * ζ < |torSmooth R_sm h b a - r|} := by
          ext a; simp [IsFalseLabel, hnear, h1]
        rw [hset]; exact isOpen_lt continuous_const ((hcont.sub continuous_const).abs) |>.measurableSet
      · have hset : {a : Position d n | (∃ c_b ∈ torVisWall lbl R_w N_th, torDist b c_b ≤ R_w) ∧
            IsFalseLabel ζ l r (torSmooth R_sm h b a) (lbl b)} =
            {a : Position d n | |torSmooth R_sm h b a - l| < ζ} ∪
            {a : Position d n | |torSmooth R_sm h b a - r| < ζ} := by
          ext a; simp [IsFalseLabel, hnear, h2]
        rw [hset]
        exact (isOpen_lt ((hcont.sub continuous_const).abs) continuous_const).measurableSet.union
          (isOpen_lt ((hcont.sub continuous_const).abs) continuous_const).measurableSet
    · have hset : {a : Position d n | (∃ c_b ∈ torVisWall lbl R_w N_th, torDist b c_b ≤ R_w) ∧
          IsFalseLabel ζ l r (torSmooth R_sm h b a) (lbl b)} = ∅ := by
        ext a; simp [hnear]
      rw [hset]; exact MeasurableSet.empty
  have h1_ratio : b_deep / (M : ℝ) ^ d ≤
      (c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d / ((2 * (R_w + D0_n) + 1 : ℕ) : ℝ) ^ d := by
    have hpow : (r_lip / (16 * (M : ℝ))) ^ d * (c_mid / 2) = b_deep / (M : ℝ) ^ d := by
      rw [hbdeep_eq, div_pow, div_pow, mul_pow]; field_simp [hM_pos.ne']
    rw [← hpow]; exact hratio_δ
  have h2_ratio : (c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d * ((2 * R_w + 1 : ℕ) : ℝ) ^ d /
      ((2 * (R_w + D0_n) + 1 : ℕ) : ℝ) ^ d ≤ C_f_deep := by
    unfold C_f_deep
    rw [div_le_iff₀ (by positivity)]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d) (by positivity)
    exact_mod_cast (show 2 * R_w + 1 ≤ 2 * (R_w + D0_n) + 1 by omega)
  have hdeep_tot := labelMean_mono_ae (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) hψ hζ0 u
    (fun lbl => BM.const ((b_deep / (M : ℝ) ^ d) * ((torVisWall lbl R_w N_th).card : ℝ)))
    (fun lbl => (BM.sum Finset.univ fun z _ => hbm_pay z).add ((BM.const C_f_deep).mul (hbm_fΓ lbl)))
    fun y hy_sep hy_cube lbl => by
      have hpt := (pointwise_layers_and_seam hd g hβ_pos hγ hh_r5 hγh1 hγh hR_2h hlr hζ hc hbcn hKb
        hM hD0_1 hR_range hRJ hs1 hsJ hν_big h2R_lip hsm_lip_h hpatch_β
        y hy_sep hy_cube lbl (N := N_th)).2.2.1
      dsimp only at hpt
      rw [← hcmid_eq] at hpt
      have hpt' : (c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d / ((2 * (R_w + D0_n) + 1 : ℕ) : ℝ) ^ d *
          ((torVisWall lbl R_w N_th).card : ℝ) -
        (c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d * ((2 * R_w + 1 : ℕ) : ℝ) ^ d /
          ((2 * (R_w + D0_n) + 1 : ℕ) : ℝ) ^ d *
          ((Finset.univ.filter fun b : Block d ν =>
            (∃ c_b ∈ torVisWall lbl R_w N_th, torDist b c_b ≤ R_w) ∧
              IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b)).card : ℝ) ≤
        ∑ z ∈ (torVisWall lbl R_w N_th).filter
          (fun z => (5 * M + 1) * D0_n < wallDepth (torVisWall lbl R_w N_th) z),
          torPay g β γ h l r c (fun a => torDensity h a y) z := by
        refine (le_of_eq ?_).trans (hpt.trans (le_of_eq ?_))
        · congr 1; congr 1; congr 1; congr 1; ext b; simp [R_w]
        · refine Finset.sum_congr (by ext z; simp [R_w]) (fun _ _ => rfl)
      have hsub_all : ∑ z ∈ (torVisWall lbl R_w N_th).filter
          (fun z => (5 * M + 1) * D0_n < wallDepth (torVisWall lbl R_w N_th) z),
          torPay g β γ h l r c (fun a => torDensity h a y) z ≤
          ∑ z : Block d ν, torPay g β γ h l r c (fun a => torDensity h a y) z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ =>
          torPay_nonneg g hβ_pos hγ hh0 hc.le _ z
      have hW1 := mul_le_mul_of_nonneg_right h1_ratio (Nat.cast_nonneg (torVisWall lbl R_w N_th).card)
      have hf1 := mul_le_mul_of_nonneg_right h2_ratio (Nat.cast_nonneg (Finset.univ.filter fun b : Block d ν =>
        (∃ c_b ∈ torVisWall lbl R_w N_th, torDist b c_b ≤ R_w) ∧
          IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b)).card)
      linarith only [hpt', hsub_all, hW1, hf1]
  rw [labelMean_const_mul, labelMean_add hψ hζ0 u (fun _ => BM.sum Finset.univ fun z _ => hbm_pay z)
    (fun lbl => (BM.const C_f_deep).mul (hbm_fΓ lbl)), labelMean_const_mul] at hdeep_tot
  have hEf_le : labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
      (fun y lbl => ((Finset.univ.filter fun b : Block d ν =>
        (∃ c_b ∈ torVisWall lbl R_w N_th, torDist b c_b ≤ R_w) ∧
          IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b)).card : ℝ)) ≤ η * W := by
    have hρ_gap : 4 * ζ ≤ |l - r| := by rw [hζ, abs_of_neg (by linarith)]; linarith
    have h1 : labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
        (fun y lbl => ((Finset.univ.filter fun b : Block d ν =>
          (∃ c_b ∈ torVisWall lbl R_w N_th, torDist b c_b ≤ R_w) ∧
            IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b)).card : ℝ)) ≤ (η / 2) * W + tail_f := by
      have hRHS_eq : (η / 2) * W + tail_f =
          ∑ i, u.p i * ∑ σ, ∫ y,
            ((η / 2) * (∑ lbl : Block d ν → Fin 3,
              familyProb (labelProb ψ B ζ l r) (fun b => torSmooth R_sm h b y) lbl *
                ((torVisWall lbl R_w N_th).card : ℝ)) + tail_f) * ‖(u.wave i).val σ y‖ ^ 2 := by
        calc (η / 2) * W + tail_f
            = labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
                (fun _ lbl => (η / 2) * ((torVisWall lbl R_w N_th).card : ℝ) + tail_f) := by
              rw [labelMean_add hψ hζ0 u
                (fun lbl => BM.const ((η / 2) * ((torVisWall lbl R_w N_th).card : ℝ))) (fun _ => BM.const tail_f),
                labelMean_const_mul, labelMean_const]
          _ = ∑ i, u.p i * ∑ σ, ∫ y,
                ((η / 2) * (∑ lbl : Block d ν → Fin 3,
                  familyProb (labelProb ψ B ζ l r) (fun b => torSmooth R_sm h b y) lbl *
                    ((torVisWall lbl R_w N_th).card : ℝ)) + tail_f) * ‖(u.wave i).val σ y‖ ^ 2 := by
              unfold labelMean
              refine Finset.sum_congr rfl fun i _ => congrArg (u.p i * ·) (Finset.sum_congr rfl fun σ _ =>
                integral_congr_ae (.of_forall fun y => ?_))
              dsimp only
              have h1' : ∑ lbl : Block d ν → Fin 3,
                  familyProb (labelProb ψ B ζ l r) (fun b => torSmooth R_sm h b y) lbl *
                    ((η / 2) * ((torVisWall lbl R_w N_th).card : ℝ) + tail_f) =
                  (η / 2) * (∑ lbl : Block d ν → Fin 3,
                    familyProb (labelProb ψ B ζ l r) (fun b => torSmooth R_sm h b y) lbl *
                      ((torVisWall lbl R_w N_th).card : ℝ)) + tail_f := by
                simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, familyProb_sum_one, one_mul]
                congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun lbl _ => by ring
              rw [h1']
      rw [hRHS_eq]; unfold labelMean
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) (u.nonneg i)
      have hint1 := Tensor.integrable_bm (u.wave i)
        (BM.sum Finset.univ fun lbl _ => (familyProb_torSmooth_bm (B := B) (R_sm := R_sm) (h := h) (l := l) (r := r) hψ hζ0 lbl).mul (hbm_fΓ lbl)) σ
      have hint2 := Tensor.integrable_bm (u.wave i)
        (((BM.const (η / 2)).mul (BM.sum (Finset.univ : Finset (Block d ν → Fin 3)) fun lbl _ =>
          (familyProb_torSmooth_bm (B := B) (R_sm := R_sm) (h := h) (l := l) (r := r) hψ hζ0 lbl).mul (BM.const ((torVisWall lbl R_w N_th).card : ℝ)))).add (BM.const tail_f)) σ
      refine integral_mono_ae hint1 hint2 (.of_forall fun y => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      have hfl := tor_false_labels_pointwise hd hψ hB_nn hζ0 hρ_gap hη_pos hRw_1 hNν (fun b => torSmooth R_sm h b y)
      refine (le_of_eq ?_).trans hfl
      refine Finset.sum_congr rfl fun lbl _ => congrArg _ (congrArg Nat.cast (congrArg Finset.card ?_))
      ext b; simp [Finset.mem_filter]
    linarith [htail_f_le]
  have hhalf : (b_deep / (2 * (M : ℝ) ^ d)) * W ≤ ε_W_targ * (ν : ℝ) ^ d := by
    have h1 : C_f_deep * (η * W) ≤ (b_deep / (4 * (M : ℝ) ^ d)) * W := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hη_deep hW_nn
    have h2 : C_f_deep * labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
        (fun y lbl => ((Finset.univ.filter fun b : Block d ν =>
          (∃ c_b ∈ torVisWall lbl R_w N_th, torDist b c_b ≤ R_w) ∧
            IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b)).card : ℝ)) ≤ C_f_deep * (η * W) :=
      mul_le_mul_of_nonneg_left hEf_le (by unfold C_f_deep; positivity)
    have h1' : (b_deep / (4 * (M : ℝ) ^ d)) * W = (1 / 4) * ((b_deep / (M : ℝ) ^ d) * W) := by ring
    have h3 : (b_deep / (2 * (M : ℝ) ^ d)) * W ≤ (3 / 4) * ((b_deep / (M : ℝ) ^ d) * W) := by
      have : 0 ≤ (b_deep / (M : ℝ) ^ d) * W := by positivity
      linarith [show (b_deep / (2 * (M : ℝ) ^ d)) * W = (1 / 2) * ((b_deep / (M : ℝ) ^ d) * W) by ring]
    have hdt : (b_deep / (M : ℝ) ^ d) * W ≤
        labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
          (fun y _ => ∑ z : Block d ν, torPay g β γ h l r c (fun a => torDensity h a y) z) +
        C_f_deep * labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
          (fun y lbl => ((Finset.univ.filter fun b : Block d ν =>
            (∃ c_b ∈ torVisWall lbl R_w N_th, torDist b c_b ≤ R_w) ∧
              IsFalseLabel ζ l r (torSmooth R_sm h b y) (lbl b)).card : ℝ)) := hdeep_tot
    have hpay' : labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
        (fun y _ => ∑ z : Block d ν, torPay g β γ h l r c (fun a => torDensity h a y) z) ≤
        ε_W_targ * (ν : ℝ) ^ d := hE_pay_le
    linarith [hdt, hpay', h1, h1', h2, h3]
  rw [div_le_iff₀ hνd_pos]
  have hpos : 0 < b_deep / (2 * (M : ℝ) ^ d) := by positivity
  have h4 := hhalf.trans (mul_le_mul_of_nonneg_right hEw2 hνd_pos.le)
  nlinarith

set_option maxHeartbeats 500000 in
/-- Case A final contradiction: combines `tor_splitting` (`hsplit_ineq`), `tor_gluing` on `A1` and `A2`,
Markov + isoperimetry, and the pre-established smallness bounds to derive `False`. -/
private lemma gap_caseA_contra [NeZero ν] (hd : 2 ≤ d) (hν2 : 2 ≤ ν)
    (g : Gas d) {α β γ h δ R_sm x μ l r m ε ζ c₃ C_cor C_blk Lc c_mid Cap B η κ τ s Kψ Kb : ℝ}
    {ε_main ε₂_targ A_glu c_θ c_iso D : ℝ} {ψ : ℝ → ℝ}
    {M j₀ D0_n s_lip N_th : ℕ}
    (hψ : IsCutoff ψ) (hα : 0 < α) (hβ_pos : 0 < β) (hβ_hi : β ≤ 2 * α) (hγ : 0 < γ)
    (hh_r5 : g.r + 5 ≤ h) (hγh1 : γ * h ≤ 1) (hγh : γ * h = δ)
    (hlr : l < r) (hζ : ζ = (r - l) / 16) (hε : 0 < ε)
    (hm_lo : l + ε ≤ m) (hm_hi : m ≤ r - ε)
    (hn_close : |(n : ℝ) / ((ν : ℝ) * h) ^ d - m| ≤ ε / 8)
    (hc3 : 0 < c₃) (hCcor_pos : 0 < C_cor) (hCap : 0 ≤ Cap) (hCap_eq : Cap = ((d : ℝ) + 3) ^ d + max |l| |r|)
    (hcmid : 0 < c_mid) (hη_pos : 0 < η) (hεmain_pos : 0 < ε_main) (hε₂_targ : 0 < ε₂_targ)
    (hAglu_pos : 0 < A_glu) (hcθ_eq : c_θ = ε / (4 * (r - l))) (hciso_eq : c_iso = ε ^ 2 / (8 * (d : ℝ) * (r - l) ^ 2))
    (hAglu_ge : (2 / c_θ) * (2 + 2 * α * (Cap + 1)) ≤ A_glu)
    (hε₂_le1 : ε₂_targ ≤ (c₃ / (32 * A_glu)) ^ 2) (hε₂_le2 : ε₂_targ ≤ 1 / 2)
    (hε₂_le3 : ε₂_targ ≤ (1 / 8) * (ε / 8) ^ 2)
    (hεm_le1 : ε_main ≤ c₃ / 64) (hεm_le2 : ε_main ≤ c₃ / (32 * A_glu))
    (hM : 1 ≤ M) (hj₀ : j₀ < M) (hD0_1 : 1 ≤ D0_n) (hR_range_D0 : ⌈1 / (γ * h)⌉₊ + 2 ≤ D0_n)
    (hRν : (5 * M + 2) * D0_n ≤ ν)
    (hν_kac : 2 * (⌈1 / (γ * h)⌉₊ + 4) < ν)
    (u : Canonical g (cube d ((ν : ℝ) * h)) n)
    (hD : 0 ≤ D)
    (hQ : ∀ P_part, Outcome (torPartProb (n := n) hd ψ B ζ l r R_sm h
      (Nat.mul_pos (by omega) (by omega) : 1 ≤ (5 * M + 2) * D0_n) N_th ((5 * (M - j₀) - 2) * D0_n) P_part) D)
    (sys : TorMeasuredSystem g β γ h x D u
      (torPartProb (n := n) hd ψ B ζ l r R_sm h
        (Nat.mul_pos (by omega) (by omega) : 1 ≤ (5 * M + 2) * D0_n) N_th ((5 * (M - j₀) - 2) * D0_n)) hD hQ C_cor)
    (hvar1 : ∑ P_part : TorPartition d ν,
      measProb u (torPartProb (n := n) hd ψ B ζ l r R_sm h
        (Nat.mul_pos (by omega) (by omega) : 1 ≤ (5 * M + 2) * D0_n) N_th ((5 * (M - j₀) - 2) * D0_n)) P_part *
      ∑ b ∈ P_part.A1, measMean u (torPartProb (n := n) hd ψ B ζ l r R_sm h
        (Nat.mul_pos (by omega) (by omega) : 1 ≤ (5 * M + 2) * D0_n) N_th ((5 * (M - j₀) - 2) * D0_n)) P_part
        (fun y => (torDensity h b y - l) ^ 2) ≤ ε₂_targ * (ν : ℝ) ^ d)
    (hvar2 : ∑ P_part : TorPartition d ν,
      measProb u (torPartProb (n := n) hd ψ B ζ l r R_sm h
        (Nat.mul_pos (by omega) (by omega) : 1 ≤ (5 * M + 2) * D0_n) N_th ((5 * (M - j₀) - 2) * D0_n)) P_part *
      ∑ b ∈ P_part.A2, measMean u (torPartProb (n := n) hd ψ B ζ l r R_sm h
        (Nat.mul_pos (by omega) (by omega) : 1 ≤ (5 * M + 2) * D0_n) N_th ((5 * (M - j₀) - 2) * D0_n)) P_part
        (fun y => (torDensity h b y - r) ^ 2) ≤ ε₂_targ * (ν : ℝ) ^ d)
    (hW_small : labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
        (fun _ lbl => ((torVisWall lbl ((5 * M + 2) * D0_n) N_th).card : ℝ)) / (ν : ℝ) ^ d ≤
      (1 / 4) * (ε / (8 * (Cap + 1))))
    (htail_f_le : (ν : ℝ) ^ d * ∑ k ∈ Finset.Icc (N_th + 1) (ν ^ d),
        ((9 : ℝ) ^ d) ^ k * (((2 * ((5 * M + 2) * D0_n) + 1 : ℕ) : ℝ) ^ d * (k : ℝ)) *
          ((2 : ℝ) ^ ((2 * ((5 * M + 2) * D0_n) + 1) ^ d)) ^ k * Real.exp (-(η * B / 4) * (k : ℝ)) ≤
      (η / 2) * labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
        (fun _ lbl => ((torVisWall lbl ((5 * M + 2) * D0_n) N_th).card : ℝ)))
    (htail_H_le : (ν : ℝ) ^ d * ∑ k ∈ Finset.Icc (N_th + 1) (ν ^ d),
        ((9 : ℝ) ^ d) ^ k * (1 + (κ * h ^ d) * (k : ℝ)) * Real.exp (-(κ * h ^ d) * (k : ℝ)) ≤
      labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
        (fun _ lbl => ((torVisWall lbl ((5 * M + 2) * D0_n) N_th).card : ℝ)))
    (hsplit_ineq :
      let R_w : ℕ := (5 * M + 2) * D0_n
      let cutD := (5 * (M - j₀) - 2) * D0_n
      let Q := torPartProb (n := n) hd ψ B ζ l r R_sm h (Nat.mul_pos (by omega) (by omega) : 1 ≤ R_w) N_th cutD
      let W := labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
        (fun _ lbl => ((torVisWall lbl R_w N_th).card : ℝ))
      let ε_pair := (3 : ℝ) ^ d * phiInterC g / h + 2 * β * (((d : ℝ) + 3) ^ d) ^ 2 * Glue.oscillation g (γ * h)
      let tail_f := (ν : ℝ) ^ d * ∑ k ∈ Finset.Icc (N_th + 1) (ν ^ d),
        ((9 : ℝ) ^ d) ^ k * (((2 * R_w + 1 : ℕ) : ℝ) ^ d * (k : ℝ)) *
          ((2 : ℝ) ^ ((2 * R_w + 1) ^ d)) ^ k * Real.exp (-(η * B / 4) * (k : ℝ))
      let tail_H := (ν : ℝ) ^ d * ∑ k ∈ Finset.Icc (N_th + 1) (ν ^ d),
        ((9 : ℝ) ^ d) ^ k * (1 + (κ * h ^ d) * (k : ℝ)) * Real.exp (-(κ * h ^ d) * (k : ℝ))
      let C_fish := g.K * (32 * (d : ℝ) * ((radiusSet d 1).card : ℝ) ^ 2 * (4 : ℝ) ^ (2 * d) *
        (5 * (R_sm / h)) ^ d * (5 * ((d : ℝ) + 3)) ^ d * (2 * (R_w : ℝ) + 3) ^ d *
        (Kψ / ζ) ^ 2 * Kb ^ 2 * (B ^ 2 / R_sm ^ (d + 2)))
      let C_fΓ := (c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d + β * Cap ^ 2
      phaseFreeEnergy (β := β) (γ := γ) (x := x) u Q hD hQ sys.S (fun P_part => P_part.A1) l +
      phaseFreeEnergy (β := β) (γ := γ) (x := x) u Q hD hQ sys.S (fun P_part => P_part.A2) r -
      pv g.reference α μ * h ^ d * (∑ P_part, measProb u Q P_part * (P_part.A0.card : ℝ)) +
      (2 * c₃ - C_fΓ * (η / 2) - (C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h + ε_pair) -
        C_fish / h ^ d - g.T * (κ * h ^ d + 1 + (3 : ℝ) ^ d * Real.log 2) / h ^ d) * h ^ d * W -
      C_fΓ * h ^ d * tail_f - g.T * Real.log 2 - g.T * tail_H ≤
      -u.payoff (wrapPot g β γ ((ν : ℝ) * h)) x)
    (hpv_wp : pv g.reference α μ - wrapPressure g β γ x ((ν : ℝ) * h) ≤ 4 * ε_main)
    (hu_gap : wrapTot g β γ x ((ν : ℝ) * h) - u.payoff (wrapPot g β γ ((ν : ℝ) * h)) x ≤
      2 * g.T * Real.log (Canonical.scale d * ((ν : ℝ) * h) ^ d) + 2)
    (hε_pair_le : (3 : ℝ) ^ d * phiInterC g / h + 2 * β * (((d : ℝ) + 3) ^ d) ^ 2 * Glue.oscillation g (γ * h) ≤ ε_main)
    (hblk_tot : C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h ≤ 3 * ε_main)
    (hη_split : ((c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d + (2 * α) * Cap ^ 2) * η ≤ c₃ / 8)
    (hCfish_le : g.K * (32 * (d : ℝ) * ((radiusSet d 1).card : ℝ) ^ 2 * (4 : ℝ) ^ (2 * d) *
      (5 * (R_sm / h)) ^ d * (5 * ((d : ℝ) + 3)) ^ d * (2 * (((5 * M + 2) * D0_n : ℕ) : ℝ) + 3) ^ d *
      (Kψ / ζ) ^ 2 * Kb ^ 2 * (B ^ 2 / R_sm ^ (d + 2))) / h ^ d ≤ c₃ / 32)
    (hT_ent_le : g.T * (κ * h ^ d + 1 + (3 : ℝ) ^ d * Real.log 2) / h ^ d + g.T / h ^ d ≤ c₃ / 8)
    (hh_cor_W : 2 * C_cor * (2 * (3 : ℝ) ^ d) / (c₃ / 16) + 1 ≤ h)
    (hh_cor_ν : 2 * C_cor / ((c₃ / 16) * c_iso) + 1 ≤ h)
    (hlog_ν : 2 * g.T * Real.log (Canonical.scale d * ((ν : ℝ) * h) ^ d) + 2 + g.T * Real.log 2 ≤
      (c₃ / 16) * c_iso * h ^ d * (ν : ℝ) ^ (d - 1)) :
    False := by
  classical
  let R_w : ℕ := (5 * M + 2) * D0_n
  let hRw_1 : 1 ≤ R_w := Nat.mul_pos (by omega) (by omega)
  let cutD : ℕ := (5 * (M - j₀) - 2) * D0_n
  let Q := torPartProb (ν := ν) (n := n) hd ψ B ζ l r R_sm h hRw_1 N_th cutD
  let W : ℝ := labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
    (fun _ lbl => ((torVisWall lbl R_w N_th).card : ℝ))
  let M₀ : ℝ := ((d : ℝ) + 3) ^ d
  have hr0 : 0 ≤ g.r := zero_le_one.trans g.short.one_le
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  have hhd_pos : 0 < h ^ d := pow_pos hh0 d
  have hζ0 : 0 < ζ := by linarith
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (NeZero.pos ν)
  have hνd_pos : (0 : ℝ) < (ν : ℝ) ^ d := pow_pos hν_pos d
  have hcθ_pos : 0 < c_θ := by rw [hcθ_eq]; positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hciso_pos : 0 < c_iso := by rw [hciso_eq]; positivity
  have hW_nn : 0 ≤ W := by
    unfold W labelMean
    refine Finset.sum_nonneg fun i _ => mul_nonneg (u.nonneg i) (Finset.sum_nonneg fun σ _ =>
      integral_nonneg fun y => mul_nonneg (Finset.sum_nonneg fun lbl _ =>
        mul_nonneg (Finset.prod_nonneg fun _ _ => (labelProb_pos _ _ _ _ _ _ _).le) (Nat.cast_nonneg _)) (sq_nonneg _))
  -- 1. Markov + Isoperimetry!
  have hW_sm' : labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
      (fun _ lbl => ((torVisWall lbl R_w N_th).card : ℝ)) / (ν : ℝ) ^ d ≤
      (1 / 4) * (ε / (8 * ((((d : ℝ) + 3) ^ d + max |l| |r|) + 1))) := by
    rwa [← hCap_eq]
  obtain ⟨hθ1_ge, hθ2_ge, hW_iso⟩ := markov_iso_and_fractions hd hν2 hψ hh1 hζ0 hlr hε hm_lo hm_hi
    hn_close hRw_1 u hQ hvar1 hvar2 (by linarith) hW_sm'
  -- 2. Apply Proposition 5.2 (tor_gluing) to A1 (ρ = l) and A2 (ρ = r)!
  have hprob_nn (P_part : TorPartition d ν) : 0 ≤ measProb u Q P_part := measProb_nonneg hQ P_part
  have hprob_tot : ∑ P_part : TorPartition d ν, measProb u Q P_part = 1 :=
    measProb_sum_one hQ (torPartProb_sum hd ψ B ζ l r R_sm h hRw_1 N_th cutD)
  let R_range : ℕ := ⌈1 / (γ * h)⌉₊ + 2
  have hRr_1 : 1 ≤ R_range := by unfold R_range; omega
  have hJ_sum := torLowKac_sum_le g hβ_pos hγ hh0 hγh1 (ν := ν)
  have hJ_symm := torLowKac_symm g hβ_pos hγ hh0 hν_kac
  have hJ_supp : ∀ k : Block d ν, R_range < torDist k 0 → torLowKac g β γ h k = 0 :=
    fun k hk => torLowKac_supp g hβ_pos hγ hh0 hν_kac hk
  have hcap_n (ρ : ℝ) (hρ : ρ = l ∨ ρ = r) (P_part : TorPartition d ν) (hP : 0 < measProb u Q P_part)
      (b : Block d ν) : |measNum u Q P_part b / h ^ d - ρ| ≤ Cap := by
    have h1 : 0 ≤ measNum u Q P_part b / h ^ d := by
      rw [← measMean_torDensity]; exact measMean_nonneg (hQ P_part) hP.le fun _ _ _ => div_nonneg (Nat.cast_nonneg _) hhd_pos.le
    have h2 : measNum u Q P_part b / h ^ d ≤ M₀ := by
      rw [← measMean_torDensity]
      have hle := measMean_mono_ae (u := u) (Q := Q) (hQ P_part) hP.le (torDensity_bm h b) (BM.const M₀) fun y hs _ => by
        unfold torDensity M₀; rw [div_le_iff₀ hhd_pos]
        have hocc : ((occupants h (torLift b) y).card : ℝ) ≤ cellCount d h :=
          card_le_cellCount hs _ (fun a => h * ((torLift b a : ℤ) : ℝ)) hh0.le fun i hi a => by
            have := (mem_selected.mp hi) a (mem_univ _); exact ⟨this.1, this.2.le⟩
        have hc1 : cellCount d h ≤ ((d : ℝ) + 3) ^ d * h ^ d := by
          unfold cellCount; rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) d
        exact hocc.trans hc1
      rwa [measMean_const hP] at hle
    have hρm : |ρ| ≤ max |l| |r| := by rcases hρ with rfl | rfl; exact le_max_left _ _; exact le_max_right _ _
    rw [hCap_eq]
    exact (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg h1]; exact h2) hρm)
  have hpair_ap' : ∃ β' : Block d ν → ℝ, (∀ k, 0 ≤ β' k) ∧ (∑ k, β' k ≤ ε_main) ∧
      (∀ k, R_range < torDist k 0 → β' k = 0) ∧
      ∀ z, 0 < measProb u Q z → ∀ b c_b : Block d ν, b ≠ c_b →
        |-measPair (β := β) (γ := γ) u Q z b c_b -
          h ^ d * (h ^ d * torLowKac g β γ h (c_b - b)) *
            measMean u Q z (fun y => torDensity h b y * torDensity h c_b y)| ≤ β' (c_b - b) * h ^ d := by
    obtain ⟨β', h1', h2', h3', h4'⟩ := tor_pair_approx g hβ_pos hγ hh_r5 hγh1 hν_kac u Q hQ
    have hosc_nn : 0 ≤ Glue.oscillation g (γ * h) :=
      sub_nonneg.mpr (integral_mono (step_int g.long (mul_pos hγ hh0) hγh1 false)
        (step_int g.long (mul_pos hγ hh0) hγh1 true) (step_le g (mul_pos hγ hh0)))
    have h2'' : ∑ k, β' k ≤ ε_main := h2'.trans (by
      linarith [hε_pair_le, show 0 ≤ β * (((d : ℝ) + 3) ^ d) ^ 2 * Glue.oscillation g (γ * h) by positivity])
    exact ⟨β', h1', h2'', h3', h4'⟩
  have hmiss_side (sel : TorPartition d ν → Finset (Block d ν))
      (hcross_sub : ∀ lbl (k : Block d ν), torDist k 0 ≤ D0_n →
        (sel (buildPartition hd lbl hRw_1 N_th cutD)).filter (fun b => b + k ∉ sel (buildPartition hd lbl hRw_1 N_th cutD)) ⊆
          torVisWall lbl R_w N_th) :
      ∀ k : Block d ν, torDist k 0 ≤ R_range →
        ∑ P_part : TorPartition d ν, measProb u Q P_part *
          (((sel P_part).filter fun b => b + k ∉ sel P_part).card : ℝ) ≤ W := by
    intro k hk
    have hkD : torDist k 0 ≤ D0_n := hk.trans hR_range_D0
    have heq : ∑ P_part : TorPartition d ν, measProb u Q P_part *
        (((sel P_part).filter fun b => b + k ∉ sel P_part).card : ℝ) =
        labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
          (fun _ lbl => (((sel (buildPartition hd lbl hRw_1 N_th cutD)).filter
            fun b => b + k ∉ sel (buildPartition hd lbl hRw_1 N_th cutD)).card : ℝ)) := by
      rw [← expected_partition_eq_labelMean hd u hRw_1 N_th cutD hQ
        (fun P _ => (((sel P).filter fun b => b + k ∉ sel P).card : ℝ)) (fun _ => BM.const _)]
      refine Finset.sum_congr rfl fun P _ => ?_
      rcases (hprob_nn P).eq_or_lt with hz0 | hz
      · rw [← hz0]; ring
      · rw [measMean_const hz]
    rw [heq]
    exact labelMean_mono_ae (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) hψ hζ0 u
      (fun _ => BM.const _) (fun _ => BM.const _) fun _ _ _ lbl =>
      by exact_mod_cast Finset.card_le_card (hcross_sub lbl k hkD)
  have hcut_hi : cutD + D0_n ≤ R_w := by
    have : (5 * (M - j₀) - 2) + 1 ≤ 5 * M + 2 := by omega
    have := Nat.mul_le_mul_right D0_n this; unfold cutD R_w; linarith
  have hcut_lo : D0_n < cutD := by
    have : 1 < 5 * (M - j₀) - 2 := by omega
    have := Nat.mul_lt_mul_of_pos_right this (show 0 < D0_n by omega); unfold cutD; linarith
  have hmiss1 := hmiss_side TorPartition.A1 fun lbl k hkD b hb => by
    obtain ⟨hb1, hbk⟩ := Finset.mem_filter.mp hb
    have hdist : torDist b (b + k) ≤ D0_n := by
      have heq : torDist b (b + k) = torDist k 0 := by
        rw [torDist_symm]; have := torDist_add_right k 0 b; simpa [add_comm] using this
      omega
    exact ((buildPartition_cross hd lbl hRw_1 N_th cutD D0_n hRν hcut_hi hcut_lo).1 b hb1 (b + k) hbk hdist).1
  have hmiss2 := hmiss_side TorPartition.A2 fun lbl k hkD b hb => by
    obtain ⟨hb2, hbk⟩ := Finset.mem_filter.mp hb
    have hdist : torDist b (b + k) ≤ D0_n := by
      have heq : torDist b (b + k) = torDist k 0 := by
        rw [torDist_symm]; have := torDist_add_right k 0 b; simpa [add_comm] using this
      omega
    exact ((buildPartition_cross hd lbl hRw_1 N_th cutD D0_n hRν hcut_hi hcut_lo).2 b hb2 (b + k) hbk hdist).1
  have hθ1_ge' : c_θ ≤ (∑ P_part : TorPartition d ν, measProb u Q P_part * (P_part.A1.card : ℝ)) / (ν : ℝ) ^ d := by
    rw [hcθ_eq]; exact hθ1_ge
  have hθ2_ge' : c_θ ≤ (∑ P_part : TorPartition d ν, measProb u Q P_part * (P_part.A2.card : ℝ)) / (ν : ℝ) ^ d := by
    rw [hcθ_eq]; exact hθ2_ge
  have hglu1 := tor_gluing u Q hD hQ sys hβ_pos hγ hh1 hCcor_pos.le hCap hεmain_pos.le hε₂_targ.le hW_nn
    hprob_nn hprob_tot TorPartition.A1 (lt_of_lt_of_le hcθ_pos hθ1_ge') R_range hRr_1
    hJ_sum hJ_symm hJ_supp (hcap_n l (Or.inl rfl)) hpair_ap'
    (fun z hz b c_b => measMean_pair_sq (hQ z) hz l b c_b)
    (fun z hz b c_b => measMean_pair_id (hQ z) hz l b c_b)
    hvar1 (fun z hz b => measMean_nonneg (hQ z) hz.le fun _ _ _ => sq_nonneg _) hmiss1
  have hglu2 := tor_gluing u Q hD hQ sys hβ_pos hγ hh1 hCcor_pos.le hCap hεmain_pos.le hε₂_targ.le hW_nn
    hprob_nn hprob_tot TorPartition.A2 (lt_of_lt_of_le hcθ_pos hθ2_ge') R_range hRr_1
    hJ_sum hJ_symm hJ_supp (hcap_n r (Or.inr rfl)) hpair_ap'
    (fun z hz b c_b => measMean_pair_sq (hQ z) hz r b c_b)
    (fun z hz b c_b => measMean_pair_id (hQ z) hz r b c_b)
    hvar2 (fun z hz b => measMean_nonneg (hQ z) hz.le fun _ _ _ => sq_nonneg _) hmiss2
  -- 3. Combine tor_splitting + hglu1 + hglu2!
  let θ₀ : ℝ := (∑ P_part : TorPartition d ν, measProb u Q P_part * (P_part.A0.card : ℝ)) / (ν : ℝ) ^ d
  let θ₁ : ℝ := (∑ P_part : TorPartition d ν, measProb u Q P_part * (P_part.A1.card : ℝ)) / (ν : ℝ) ^ d
  let θ₂ : ℝ := (∑ P_part : TorPartition d ν, measProb u Q P_part * (P_part.A2.card : ℝ)) / (ν : ℝ) ^ d
  have hθ_sum : θ₀ + θ₁ + θ₂ = 1 := by
    unfold θ₀ θ₁ θ₂
    rw [← add_div, ← add_div, div_eq_one_iff_eq hνd_pos.ne']
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hterm (P_part : TorPartition d ν) :
        measProb u Q P_part * (P_part.A0.card : ℝ) + measProb u Q P_part * (P_part.A1.card : ℝ) +
        measProb u Q P_part * (P_part.A2.card : ℝ) = measProb u Q P_part * (ν : ℝ) ^ d := by
      rcases (hprob_nn P_part).eq_or_lt with hz0 | hz
      · rw [← hz0]; ring
      · have hex_lbl : ∃ lbl, buildPartition hd lbl hRw_1 N_th cutD = P_part := by
          by_contra hnone; push Not at hnone
          have hQ0 : ∀ y, Q P_part y = 0 := fun y => Finset.sum_eq_zero fun lbl hlbl =>
            (hnone lbl (Finset.mem_filter.mp hlbl).2).elim
          have hm0 : measProb u Q P_part = 0 := by unfold measProb Slice.meanPotential; simp [hQ0]
          linarith
        obtain ⟨lbl, rfl⟩ := hex_lbl
        have hd_all := buildPartition_disjoint hd lbl hRw_1 N_th cutD
        have hcard : (buildPartition hd lbl hRw_1 N_th cutD).A0.card +
            (buildPartition hd lbl hRw_1 N_th cutD).A1.card +
            (buildPartition hd lbl hRw_1 N_th cutD).A2.card = ν ^ d := by
          rw [← Finset.card_union_of_disjoint hd_all.1,
            ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_all.2.1, hd_all.2.2.1⟩),
            hd_all.2.2.2, Finset.card_univ, Fintype.card_pi]; simp [ZMod.card]
        have hcast : ((buildPartition hd lbl hRw_1 N_th cutD).A0.card : ℝ) +
            ((buildPartition hd lbl hRw_1 N_th cutD).A1.card : ℝ) +
            ((buildPartition hd lbl hRw_1 N_th cutD).A2.card : ℝ) = (ν : ℝ) ^ d := by exact_mod_cast hcard
        rw [← mul_add, ← mul_add, hcast]
    simp_rw [hterm, ← Finset.sum_mul, hprob_tot, one_mul]
  have hA0_le_W : ∑ P_part : TorPartition d ν, measProb u Q P_part * (P_part.A0.card : ℝ) ≤ W := by
    have heq : ∑ P_part : TorPartition d ν, measProb u Q P_part * (P_part.A0.card : ℝ) =
        labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
          (fun _ lbl => ((buildPartition hd lbl hRw_1 N_th cutD).A0.card : ℝ)) := by
      rw [← expected_partition_eq_labelMean hd u hRw_1 N_th cutD hQ
        (fun P _ => (P.A0.card : ℝ)) (fun _ => BM.const _)]
      refine Finset.sum_congr rfl fun P _ => ?_
      rcases (hprob_nn P).eq_or_lt with hz0 | hz
      · rw [← hz0]; ring
      · rw [measMean_const hz]
    rw [heq]
    refine labelMean_mono_ae (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) hψ hζ0 u
      (fun _ => BM.const _) (fun _ => BM.const _) fun _ _ _ lbl => ?_
    have hsub : (buildPartition hd lbl hRw_1 N_th cutD).A0 ⊆ torVisWall lbl R_w N_th := fun b hb => by
      by_contra hnot
      have hspec := (tor_domain_types hd lbl hRw_1 N_th).2.choose_spec
      have h12 : torType hd lbl hRw_1 N_th b = 1 ∨ torType hd lbl hRw_1 N_th b = 2 := by
        rw [torType_eq_choose hd lbl hRw_1 N_th hnot]; exact hspec.1 b hnot
      simp only [buildPartition, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_filter, not_or] at hb
      rcases h12 with h1' | h2'
      · exact hb.1.1 ⟨hnot, h1'⟩
      · exact hb.2.1 ⟨hnot, h2'⟩
    exact_mod_cast Finset.card_le_card hsub
  have hpv_to_wt : -θ₀ * wrapTot g β γ x ((ν : ℝ) * h) - 4 * ε_main * h ^ d * W ≤
      -pv g.reference α μ * h ^ d * (∑ P_part, measProb u Q P_part * (P_part.A0.card : ℝ)) := by
    have heq_wt : θ₀ * wrapTot g β γ x ((ν : ℝ) * h) =
        wrapPressure g β γ x ((ν : ℝ) * h) * h ^ d * (∑ P_part, measProb u Q P_part * (P_part.A0.card : ℝ)) := by
      unfold θ₀ wrapPressure; rw [mul_pow]; field_simp [hνd_pos.ne', hhd_pos.ne']
    rw [neg_mul, heq_wt]
    have hA0_nn : 0 ≤ ∑ P_part, measProb u Q P_part * (P_part.A0.card : ℝ) :=
      Finset.sum_nonneg fun P _ => mul_nonneg (hprob_nn P) (Nat.cast_nonneg _)
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpv_wp hhd_pos.le) hA0_nn
    have h2 := mul_le_mul_of_nonneg_left hA0_le_W (show 0 ≤ 4 * ε_main * h ^ d by positivity)
    linarith
  have hglu_err :
      (1 / θ₁) * (3 * ε_main / 2 + β * (Cap * Real.sqrt ε₂_targ + ε₂_targ)) * h ^ d * W +
      (1 / θ₂) * (3 * ε_main / 2 + β * (Cap * Real.sqrt ε₂_targ + ε₂_targ)) * h ^ d * W +
      2 * (C_cor * h ^ (d - 1) * (2 * (3 : ℝ) ^ d * W)) ≤ (c₃ / 4) * h ^ d * W := by
    have h1θ1 : 1 / θ₁ ≤ 1 / c_θ := one_div_le_one_div_of_le hcθ_pos hθ1_ge'
    have h1θ2 : 1 / θ₂ ≤ 1 / c_θ := one_div_le_one_div_of_le hcθ_pos hθ2_ge'
    have hsq_le : Real.sqrt ε₂_targ ≤ c₃ / (32 * A_glu) :=
      (Real.sqrt_le_sqrt hε₂_le1).trans_eq (Real.sqrt_sq (by positivity))
    have hε2_sq : ε₂_targ ≤ Real.sqrt ε₂_targ := Real.le_sqrt_of_sq_le (by
      have h1 : ε₂_targ ≤ 1 := by linarith only [hε₂_le2]
      have h2 := mul_le_mul_of_nonneg_left h1 hε₂_targ.le
      rw [mul_one, ← sq] at h2; exact h2)
    have hbr_le : (2 / c_θ) * (3 * ε_main / 2 + β * (Cap * Real.sqrt ε₂_targ + ε₂_targ)) ≤ c₃ / 8 := by
      have h1 : 3 * ε_main / 2 + β * (Cap * Real.sqrt ε₂_targ + ε₂_targ) ≤
          (2 + 2 * α * (Cap + 1)) * (c₃ / (32 * A_glu)) := by
        have h2 : Cap * Real.sqrt ε₂_targ + ε₂_targ ≤ (Cap + 1) * (c₃ / (32 * A_glu)) := by
          have h2a := mul_le_mul_of_nonneg_left hsq_le hCap
          have h2b := hε2_sq.trans hsq_le
          linarith only [h2a, h2b]
        have h3 : β * (Cap * Real.sqrt ε₂_targ + ε₂_targ) ≤ (2 * α) * ((Cap + 1) * (c₃ / (32 * A_glu))) :=
          mul_le_mul hβ_hi h2 (by positivity) (by positivity)
        have h3a : 3 * ε_main / 2 ≤ 2 * (c₃ / (32 * A_glu)) := by linarith only [hεm_le2, hc3, hAglu_pos, hεmain_pos]
        linarith only [h3, h3a]
      have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / c_θ)
      have h6 : (2 / c_θ) * ((2 + 2 * α * (Cap + 1)) * (c₃ / (32 * A_glu))) ≤ A_glu * (c₃ / (32 * A_glu)) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hAglu_ge (by positivity)
      have h7 : A_glu * (c₃ / (32 * A_glu)) = c₃ / 32 := by field_simp [hAglu_pos.ne']
      linarith only [h4, h6, h7, hc3]
    have hcor_W : 2 * (C_cor * h ^ (d - 1) * (2 * (3 : ℝ) ^ d * W)) ≤ (c₃ / 16) * h ^ d * W := by
      have hdiv := (div_le_iff₀ (by positivity : 0 < c₃ / 16)).mp
        (show 2 * C_cor * (2 * (3 : ℝ) ^ d) / (c₃ / 16) ≤ h by linarith only [hh_cor_W])
      have hpow : h ^ d = h ^ (d - 1) * h := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
      rw [hpow]
      have h1a := mul_le_mul_of_nonneg_left hdiv (pow_nonneg hh0.le (d - 1))
      have h1 : 2 * (C_cor * h ^ (d - 1) * (2 * (3 : ℝ) ^ d)) ≤ (c₃ / 16) * (h ^ (d - 1) * h) := by
        linarith only [h1a]
      have h1w := mul_le_mul_of_nonneg_right h1 hW_nn
      linarith only [h1w]
    have hsum_12 :
        (1 / θ₁) * (3 * ε_main / 2 + β * (Cap * Real.sqrt ε₂_targ + ε₂_targ)) +
        (1 / θ₂) * (3 * ε_main / 2 + β * (Cap * Real.sqrt ε₂_targ + ε₂_targ)) ≤ c₃ / 8 := by
      have hnn : 0 ≤ 3 * ε_main / 2 + β * (Cap * Real.sqrt ε₂_targ + ε₂_targ) := by positivity
      have h1 := mul_le_mul_of_nonneg_right h1θ1 hnn
      have h2 := mul_le_mul_of_nonneg_right h1θ2 hnn
      have h2eq : (1 / c_θ) * (3 * ε_main / 2 + β * (Cap * Real.sqrt ε₂_targ + ε₂_targ)) +
        (1 / c_θ) * (3 * ε_main / 2 + β * (Cap * Real.sqrt ε₂_targ + ε₂_targ)) =
        (2 / c_θ) * (3 * ε_main / 2 + β * (Cap * Real.sqrt ε₂_targ + ε₂_targ)) := by ring
      linarith only [h1, h2, h2eq, hbr_le]
    have hmul_12 := mul_le_mul_of_nonneg_right hsum_12 (mul_nonneg hhd_pos.le hW_nn)
    have hdist12 :
        (1 / θ₁ * (3 * ε_main / 2 + β * (Cap * Real.sqrt ε₂_targ + ε₂_targ)) +
          1 / θ₂ * (3 * ε_main / 2 + β * (Cap * Real.sqrt ε₂_targ + ε₂_targ))) * (h ^ d * W) =
        (1 / θ₁) * (3 * ε_main / 2 + β * (Cap * Real.sqrt ε₂_targ + ε₂_targ)) * h ^ d * W +
        (1 / θ₂) * (3 * ε_main / 2 + β * (Cap * Real.sqrt ε₂_targ + ε₂_targ)) * h ^ d * W := by ring
    have h8eq : (c₃ / 8) * (h ^ d * W) = (c₃ / 8) * h ^ d * W := by ring
    have hnn_c3 : 0 ≤ c₃ * h ^ d * W := by positivity
    linarith only [hmul_12, hdist12, h8eq, hcor_W, hnn_c3]
  let C_f_deep : ℝ := (c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d
  let tail_f : ℝ := (ν : ℝ) ^ d * ∑ k ∈ Finset.Icc (N_th + 1) (ν ^ d),
    ((9 : ℝ) ^ d) ^ k * (((2 * R_w + 1 : ℕ) : ℝ) ^ d * (k : ℝ)) *
      ((2 : ℝ) ^ ((2 * R_w + 1) ^ d)) ^ k * Real.exp (-(η * B / 4) * (k : ℝ))
  let tail_H : ℝ := (ν : ℝ) ^ d * ∑ k ∈ Finset.Icc (N_th + 1) (ν ^ d),
    ((9 : ℝ) ^ d) ^ k * (1 + (κ * h ^ d) * (k : ℝ)) * Real.exp (-(κ * h ^ d) * (k : ℝ))
  have hsplit_main : c₃ * h ^ d * W ≤
      2 * C_cor * h ^ (d - 1) * (ν : ℝ) ^ (d - 1) +
      (2 * g.T * Real.log (Canonical.scale d * ((ν : ℝ) * h) ^ d) + 2 + g.T * Real.log 2) := by
    have hCf_le : (C_f_deep + β * Cap ^ 2) * (η / 2) ≤ c₃ / 16 := by
      have h1a := mul_le_mul_of_nonneg_right hβ_hi (sq_nonneg Cap)
      have h1 : C_f_deep + β * Cap ^ 2 ≤ C_f_deep + (2 * α) * Cap ^ 2 := by linarith only [h1a]
      have h2 := mul_le_mul_of_nonneg_right h1 hη_pos.le
      have hη_sp' : (C_f_deep + (2 * α) * Cap ^ 2) * η ≤ c₃ / 8 := hη_split
      have hdiv2 : (C_f_deep + β * Cap ^ 2) * (η / 2) = ((C_f_deep + β * Cap ^ 2) * η) / 2 := by ring
      linarith only [h2, hη_sp', hdiv2]
    have hCf_tail : (C_f_deep + β * Cap ^ 2) * h ^ d * tail_f ≤ (c₃ / 16) * h ^ d * W := by
      have h2 := mul_le_mul_of_nonneg_left htail_f_le (show 0 ≤ (C_f_deep + β * Cap ^ 2) * h ^ d by unfold C_f_deep; positivity)
      have h3 : (C_f_deep + β * Cap ^ 2) * (η / 2) * (h ^ d * W) ≤ (c₃ / 16) * (h ^ d * W) :=
        mul_le_mul_of_nonneg_right hCf_le (mul_nonneg hhd_pos.le hW_nn)
      have heq1 : (C_f_deep + β * Cap ^ 2) * h ^ d * (η / 2 * W) = (C_f_deep + β * Cap ^ 2) * (η / 2) * (h ^ d * W) := by ring
      have heq2 : (c₃ / 16) * (h ^ d * W) = (c₃ / 16) * h ^ d * W := by ring
      linarith only [h2, h3, heq1, heq2]
    have hTH_le : g.T * tail_H ≤ (g.T / h ^ d) * h ^ d * W := by
      have hc : (g.T / h ^ d) * h ^ d = g.T := div_mul_cancel₀ _ hhd_pos.ne'
      rw [hc]; exact mul_le_mul_of_nonneg_left htail_H_le g.temp_nonneg
    have hε_sp : 4 * ε_main + (C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h +
        ((3 : ℝ) ^ d * phiInterC g / h + 2 * β * M₀ ^ 2 * Glue.oscillation g (γ * h))) ≤ c₃ / 8 := by
      linarith only [hblk_tot, hε_pair_le, hεm_le1]
    have hθ_cancel : -θ₀ * wrapTot g β γ x ((ν : ℝ) * h) + -θ₁ * wrapTot g β γ x ((ν : ℝ) * h) +
        -θ₂ * wrapTot g β γ x ((ν : ℝ) * h) = -wrapTot g β γ x ((ν : ℝ) * h) := by
      have h1 : (θ₀ + θ₁ + θ₂) * wrapTot g β γ x ((ν : ℝ) * h) = wrapTot g β γ x ((ν : ℝ) * h) := by rw [hθ_sum, one_mul]
      linarith only [h1]
    let A_sp : ℝ := 2 * c₃ - (C_f_deep + β * Cap ^ 2) * (η / 2) -
        (C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h +
          ((3 : ℝ) ^ d * phiInterC g / h + 2 * β * M₀ ^ 2 * Glue.oscillation g (γ * h))) -
        g.K * (32 * (d : ℝ) * ((radiusSet d 1).card : ℝ) ^ 2 * (4 : ℝ) ^ (2 * d) *
          (5 * (R_sm / h)) ^ d * (5 * ((d : ℝ) + 3)) ^ d * (2 * (R_w : ℝ) + 3) ^ d *
          (Kψ / ζ) ^ 2 * Kb ^ 2 * (B ^ 2 / R_sm ^ (d + 2))) / h ^ d -
        g.T * (κ * h ^ d + 1 + (3 : ℝ) ^ d * Real.log 2) / h ^ d
    have hcoeff_ge : c₃ + c₃ / 4 + 4 * ε_main + c₃ / 16 + g.T / h ^ d ≤ A_sp := by
      unfold A_sp; linarith only [hCf_le, hε_sp, hCfish_le, hT_ent_le, hc3]
    have hmul_W : c₃ * h ^ d * W + (c₃ / 4) * h ^ d * W + 4 * ε_main * h ^ d * W +
        (c₃ / 16) * h ^ d * W + (g.T / h ^ d) * h ^ d * W ≤ A_sp * h ^ d * W := by
      have hm := mul_le_mul_of_nonneg_right hcoeff_ge (mul_nonneg hhd_pos.le hW_nn)
      have heqL : (c₃ + c₃ / 4 + 4 * ε_main + c₃ / 16 + g.T / h ^ d) * (h ^ d * W) =
          c₃ * h ^ d * W + (c₃ / 4) * h ^ d * W + 4 * ε_main * h ^ d * W +
          (c₃ / 16) * h ^ d * W + (g.T / h ^ d) * h ^ d * W := by ring
      have heqR : A_sp * (h ^ d * W) = A_sp * h ^ d * W := by ring
      linarith only [hm, heqL, heqR]
    have hsp' : phaseFreeEnergy (β := β) (γ := γ) (x := x) u Q hD hQ sys.S (fun P_part => P_part.A1) l +
        phaseFreeEnergy (β := β) (γ := γ) (x := x) u Q hD hQ sys.S (fun P_part => P_part.A2) r -
        pv g.reference α μ * h ^ d * (∑ P_part, measProb u Q P_part * (P_part.A0.card : ℝ)) +
        A_sp * h ^ d * W - (C_f_deep + β * Cap ^ 2) * h ^ d * tail_f - g.T * Real.log 2 - g.T * tail_H ≤
        -u.payoff (wrapPot g β γ ((ν : ℝ) * h)) x := hsplit_ineq
    have hgl1' : -θ₁ * wrapTot g β γ x ((ν : ℝ) * h) ≤
        phaseFreeEnergy (β := β) (γ := γ) (x := x) u Q hD hQ sys.S (fun P_part => P_part.A1) l +
        (1 / θ₁) * (3 * ε_main / 2 + β * (Cap * Real.sqrt ε₂_targ + ε₂_targ)) * h ^ d * W +
        C_cor * h ^ (d - 1) * ((ν : ℝ) ^ (d - 1) + 2 * (3 : ℝ) ^ d * W) := hglu1
    have hgl2' : -θ₂ * wrapTot g β γ x ((ν : ℝ) * h) ≤
        phaseFreeEnergy (β := β) (γ := γ) (x := x) u Q hD hQ sys.S (fun P_part => P_part.A2) r +
        (1 / θ₂) * (3 * ε_main / 2 + β * (Cap * Real.sqrt ε₂_targ + ε₂_targ)) * h ^ d * W +
        C_cor * h ^ (d - 1) * ((ν : ℝ) ^ (d - 1) + 2 * (3 : ℝ) ^ d * W) := hglu2
    have hcor_dist :
        C_cor * h ^ (d - 1) * ((ν : ℝ) ^ (d - 1) + 2 * (3 : ℝ) ^ d * W) +
        C_cor * h ^ (d - 1) * ((ν : ℝ) ^ (d - 1) + 2 * (3 : ℝ) ^ d * W) =
        2 * C_cor * h ^ (d - 1) * (ν : ℝ) ^ (d - 1) + 2 * (C_cor * h ^ (d - 1) * (2 * (3 : ℝ) ^ d * W)) := by ring
    linarith only [hsp', hgl1', hgl2', hpv_to_wt, hu_gap, hθ_cancel, hglu_err, hCf_tail, hTH_le, hmul_W, hcor_dist]
  have hcor_ν : 2 * C_cor * h ^ (d - 1) * (ν : ℝ) ^ (d - 1) ≤ (c₃ / 16) * c_iso * h ^ d * (ν : ℝ) ^ (d - 1) := by
    have hdiv := (div_le_iff₀ (by positivity : 0 < (c₃ / 16) * c_iso)).mp
      (show 2 * C_cor / ((c₃ / 16) * c_iso) ≤ h by linarith only [hh_cor_ν])
    have hpow : h ^ d = h ^ (d - 1) * h := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rw [hpow]
    have h1a := mul_le_mul_of_nonneg_left hdiv (pow_nonneg hh0.le (d - 1))
    have h1 : 2 * C_cor * h ^ (d - 1) ≤ (c₃ / 16) * c_iso * (h ^ (d - 1) * h) := by linarith only [h1a]
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hν_pos.le (d - 1))
  have hW_pos : 0 < c_iso * h ^ d * (ν : ℝ) ^ (d - 1) := by positivity
  have hW_lo : c_iso * h ^ d * (ν : ℝ) ^ (d - 1) ≤ h ^ d * W := by
    rw [hciso_eq]; have h1 := mul_le_mul_of_nonneg_left hW_iso hhd_pos.le; linarith only [h1]
  have hW_c3 := mul_le_mul_of_nonneg_left hW_lo hc3.le
  have hpos_c3 : 0 < c₃ * (c_iso * h ^ d * (ν : ℝ) ^ (d - 1)) := mul_pos hc3 hW_pos
  linarith only [hsplit_main, hcor_ν, hlog_ν, hW_c3, hpos_c3]

private lemma gap_ev_expB (hd : 2 ≤ d) {κ h ε Cap c_iso : ℝ}
    (hκ : 0 < κ) (hh : 0 < h) (hε : 0 < ε) (hCap : 0 ≤ Cap) (hciso : 0 < c_iso) :
    ∀ᶠ ν : ℕ in atTop,
      (ν : ℝ) ^ d * Real.exp (-(κ * h ^ d / 2) * ((ν / 8 : ℕ) : ℝ)) <
        min ((1 / 4) * (ε / (8 * (Cap + 1))) * (ν : ℝ) ^ d) (c_iso * (ν : ℝ) ^ (d - 1)) := by
  have ht0 : Tendsto (fun k : ℕ => (k : ℝ) * Real.exp (-(κ * h ^ d / 32) * (k : ℝ))) atTop (𝓝 0) := by
    have ha : 0 < κ * h ^ d / 32 := by positivity
    have h1 : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
      simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 := (h1.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha)).div_const (κ * h ^ d / 32)
    rw [zero_div] at h2
    refine h2.congr fun k => ?_
    dsimp only [Function.comp_apply]; field_simp [ha.ne']
  have htarget : 0 < min ((1 / 4) * (ε / (8 * (Cap + 1)))) c_iso := lt_min (by positivity) hciso
  filter_upwards [eventually_ge_atTop 16, ht0.eventually (gt_mem_nhds htarget)] with ν hν16 hlt
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (show 0 < ν by omega)
  have hν1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast (show 1 ≤ ν by omega)
  have hdiv8 : (ν : ℝ) / 16 ≤ ((ν / 8 : ℕ) : ℝ) := by
    have : ν ≤ 16 * (ν / 8) := by omega
    have hcast : (ν : ℝ) ≤ 16 * ((ν / 8 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hexp_le : Real.exp (-(κ * h ^ d / 2) * ((ν / 8 : ℕ) : ℝ)) ≤
      Real.exp (-(κ * h ^ d / 32) * (ν : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hdiv8 (show 0 ≤ κ * h ^ d / 2 by positivity)
    linarith
  have hpow : (ν : ℝ) ^ d = (ν : ℝ) ^ (d - 1) * (ν : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have hsmall : (ν : ℝ) * Real.exp (-(κ * h ^ d / 2) * ((ν / 8 : ℕ) : ℝ)) <
      min ((1 / 4) * (ε / (8 * (Cap + 1)))) c_iso :=
    (mul_le_mul_of_nonneg_left hexp_le hν_pos.le).trans_lt hlt
  refine lt_min ?_ ?_
  · have h1 : Real.exp (-(κ * h ^ d / 2) * ((ν / 8 : ℕ) : ℝ)) < (1 / 4) * (ε / (8 * (Cap + 1))) :=
      (le_mul_of_one_le_left (Real.exp_pos _).le hν1).trans_lt (hsmall.trans_le (min_le_left _ _))
    rw [mul_comm ((ν : ℝ) ^ d)]
    exact mul_lt_mul_of_pos_right h1 (pow_pos hν_pos d)
  · rw [hpow, mul_comm ((ν : ℝ) ^ (d - 1)), mul_assoc]
    have h1 := hsmall.trans_le (min_le_right _ _)
    have := mul_lt_mul_of_pos_right h1 (pow_pos hν_pos (d - 1))
    linarith

private lemma gap_ev_log (hd : 2 ≤ d) (g : Gas d) {h ε_main c₃ c_iso : ℝ}
    (hh : 0 < h) (hεm : 0 < ε_main) (hc3 : 0 < c₃) (hciso : 0 < c_iso) :
    ∀ᶠ ν : ℕ in atTop,
      2 * g.T * Real.log (Canonical.scale d * ((ν : ℝ) * h) ^ d) + 2 + g.T * Real.log 2 ≤
        min (ε_main * h ^ d * (ν : ℝ) ^ d) ((c₃ / 16) * c_iso * h ^ d * (ν : ℝ) ^ (d - 1)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hhd_pos : 0 < h ^ d := pow_pos hh d
  let c_targ : ℝ := min (ε_main * h ^ d) ((c₃ / 16) * c_iso * h ^ d)
  have hct_pos : 0 < c_targ := lt_min (by positivity) (by positivity)
  let C_log0 : ℝ := 2 * g.T * |Real.log (Canonical.scale d * h ^ d)| + 2 + g.T * Real.log 2
  let C_log1 : ℝ := 4 * g.T * (d : ℝ)
  have hC0_nn : 0 ≤ C_log0 := by
    unfold C_log0; have := g.temp_nonneg; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); positivity
  have hC1_nn : 0 ≤ C_log1 := by unfold C_log1; have := g.temp_nonneg; positivity
  let ν_log : ℕ := ⌈max 1 (max (2 * C_log0 / c_targ + 1) ((2 * C_log1 / c_targ + 1) ^ 2))⌉₊
  filter_upwards [eventually_ge_atTop ν_log] with ν hν
  have hν1 : 1 ≤ ν := by
    have h1 : (1 : ℝ) ≤ (ν_log : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
    have h2 : (ν_log : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
    exact_mod_cast (show (1 : ℝ) ≤ (ν : ℝ) by linarith)
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (show 0 < ν by omega)
  have hν_ge1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν1
  have hν_real : max (2 * C_log0 / c_targ + 1) ((2 * C_log1 / c_targ + 1) ^ 2) ≤ (ν : ℝ) :=
    ((le_max_right _ _).trans (Nat.le_ceil _)).trans (by exact_mod_cast hν)
  have hsc_pos : 0 < Canonical.scale d := by unfold Canonical.scale; positivity
  have hlog_bd : Real.log (Canonical.scale d * ((ν : ℝ) * h) ^ d) ≤
      |Real.log (Canonical.scale d * h ^ d)| + 2 * (d : ℝ) * Real.sqrt (ν : ℝ) := by
    rw [mul_pow, ← mul_assoc, mul_comm (Canonical.scale d), mul_assoc,
      Real.log_mul (pow_pos hν_pos d).ne' (mul_pos hsc_pos hhd_pos).ne', Real.log_pow]
    have hln : Real.log (ν : ℝ) ≤ 2 * Real.sqrt (ν : ℝ) := by
      have hsq : Real.log (ν : ℝ) = ((2 : ℕ) : ℝ) * Real.log (Real.sqrt (ν : ℝ)) := by
        rw [← Real.log_pow, Real.sq_sqrt hν_pos.le]
      norm_num at hsq; rw [hsq]
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hν_pos)]
    have := le_abs_self (Real.log (Canonical.scale d * h ^ d))
    nlinarith [mul_le_mul_of_nonneg_left hln hd_pos.le]
  have hLHS : 2 * g.T * Real.log (Canonical.scale d * ((ν : ℝ) * h) ^ d) + 2 + g.T * Real.log 2 ≤
      C_log0 + C_log1 * Real.sqrt (ν : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog_bd (show 0 ≤ 2 * g.T by linarith [g.temp_nonneg])
    unfold C_log0 C_log1; linarith
  have h1 : C_log0 ≤ (c_targ / 2) * (ν : ℝ) := by
    have hge : 2 * C_log0 / c_targ + 1 ≤ (ν : ℝ) := (le_max_left _ _).trans hν_real
    have := (div_le_iff₀ hct_pos).mp (show 2 * C_log0 / c_targ ≤ (ν : ℝ) by linarith)
    linarith
  have h2 : C_log1 * Real.sqrt (ν : ℝ) ≤ (c_targ / 2) * (ν : ℝ) := by
    have hge : (2 * C_log1 / c_targ + 1) ^ 2 ≤ (ν : ℝ) := (le_max_right _ _).trans hν_real
    have hsq : 2 * C_log1 / c_targ + 1 ≤ Real.sqrt (ν : ℝ) := by
      have := Real.sqrt_le_sqrt hge
      rwa [Real.sqrt_sq (by positivity)] at this
    have hdiv := (div_le_iff₀ hct_pos).mp (show 2 * C_log1 / c_targ ≤ Real.sqrt (ν : ℝ) by linarith)
    have hmul := mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg (ν : ℝ))
    have hmul' : 2 * (C_log1 * Real.sqrt (ν : ℝ)) ≤ c_targ * (Real.sqrt (ν : ℝ) * Real.sqrt (ν : ℝ)) := by linarith
    rw [Real.mul_self_sqrt hν_pos.le] at hmul'
    linarith
  have hpow_ge : (ν : ℝ) ≤ (ν : ℝ) ^ (d - 1) := (pow_one _).symm.trans_le (pow_le_pow_right₀ hν_ge1 (by omega))
  have hpow_ge2 : (ν : ℝ) ≤ (ν : ℝ) ^ d := (pow_one _).symm.trans_le (pow_le_pow_right₀ hν_ge1 (by omega))
  refine le_min ?_ ?_
  · have hct1 : c_targ ≤ ε_main * h ^ d := min_le_left _ _
    nlinarith [mul_le_mul_of_nonneg_left hpow_ge2 (show 0 ≤ ε_main * h ^ d by positivity)]
  · have hct2 : c_targ ≤ (c₃ / 16) * c_iso * h ^ d := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_left hpow_ge (show 0 ≤ (c₃ / 16) * c_iso * h ^ d by positivity)]

set_option maxHeartbeats 600000 in
/-- Fixed-`(γ, β, x, m)` contradiction: picks a huge torus size `ν` and near-optimal state `u`,
bounds the total payment, splits into Case A (`S_hit.Nonempty`) and Case B (`S_hit = ∅`),
and derives `False`. -/
private lemma gap_at_fixed_gamma (g : Gas d) (hd : 2 ≤ d)
    (lim : Published.ThermalLimit g)
    {α β γ h δ R_sm x μ l r m ε ζ c c₃ t_box b_cn C_blk Lc c_mid Cap C₂ b_deep r_lip : ℝ}
    {C_cor B η κ τ s Kψ Kb ε_main ε_W_targ ε₂_targ A_glu c_θ c_iso : ℝ} {ψ : ℝ → ℝ}
    {M D0_n J s_lip : ℕ}
    (hψ : IsCutoff ψ) (hKψ : ∀ t, |deriv ψ t| ≤ Kψ) (hKb : ∀ t, |deriv bump1D t| ≤ Kb)
    (hα : 0 < α) (hβ_lo : α / 2 ≤ β) (hβ_hi : β ≤ 2 * α) (hβ_pos : 0 < β) (hγ : 0 < γ)
    (hh_r5 : g.r + 5 ≤ h) (hγh1 : γ * h ≤ 1) (hγh : γ * h = δ) (hR_2h : 2 * h ≤ R_sm)
    (hlr : l < r) (hζ : ζ = (r - l) / 16) (hε : 0 < ε) (hm_lo : l + ε ≤ m) (hm_hi : m ≤ r - ε)
    (hderiv : HasDerivAt (g.p β γ) m x)
    (hc : 0 < c) (hc3 : 0 < c₃) (hbcn : 0 < b_cn) (hCcor_pos : 0 < C_cor)
    (hcmid : 0 < c_mid) (hcmid_eq : c_mid = min (c * (ζ / 4) ^ 2) (b_cn * (ζ / 2) ^ 2 / 8))
    (hCap : 0 ≤ Cap) (hCap_eq : Cap = ((d : ℝ) + 3) ^ d + max |l| |r|)
    (hC2_pos : 0 < C₂) (hC2_eq : C₂ = max (1 / c) (8 * Cap ^ 2 / (b_cn * ζ ^ 2)))
    (hbdeep : 0 < b_deep) (hbdeep_eq : b_deep = (c_mid / 2) * (r_lip / 16 : ℝ) ^ d)
    (hB_nn : 0 ≤ B) (hη_pos : 0 < η) (hη_le1 : η ≤ 1) (hκ_pos : 0 < κ)
    (hxτ : |x - μ| ≤ τ) (hβs : |β - α| ≤ s)
    (hεmain_pos : 0 < ε_main) (hε₂_targ : 0 < ε₂_targ) (hAglu_pos : 0 < A_glu)
    (hcθ_eq : c_θ = ε / (4 * (r - l))) (hciso_eq : c_iso = ε ^ 2 / (8 * (d : ℝ) * (r - l) ^ 2))
    (hAglu_ge : (2 / c_θ) * (2 + 2 * α * (Cap + 1)) ≤ A_glu)
    (hε₂_le1 : ε₂_targ ≤ (c₃ / (32 * A_glu)) ^ 2) (hε₂_le2 : ε₂_targ ≤ 1 / 2)
    (hε₂_le3 : ε₂_targ ≤ (1 / 8) * (ε / 8) ^ 2)
    (hεm_le1 : ε_main ≤ c₃ / 64) (hεm_le2 : ε_main ≤ c₃ / (32 * A_glu)) (hεm9 : 9 * ε_main ≤ ε_W_targ)
    (hEw1 : ε_W_targ ≤ ε₂_targ / (6 * C₂))
    (hEw2 : ε_W_targ ≤ (b_deep / (2 * (M : ℝ) ^ d)) * ((1 / 4) * (ε / (8 * (Cap + 1)))))
    (hM : 1 ≤ M) (hD0_1 : 1 ≤ D0_n) (hR_range_D0 : ⌈1 / (γ * h)⌉₊ + 2 ≤ D0_n)
    (hRJ : R_sm / h ≤ (J : ℝ)) (hs1 : 1 ≤ s_lip) (hsJ : s_lip + J ≤ D0_n)
    (hδ_le : δ ≤ min (t_box / 2) (1 / 2)) (hJ_def : J = ⌊t_box / δ⌋₊)
    (hsm_cl : ((radiusSet d 1).card : ℝ) * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d * (h / R_sm) ≤ ζ)
    (hsm_lip_h : 2 * ((radiusSet d 1).card : ℝ) * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d *
      ((2 + (s_lip : ℝ)) * h / R_sm) ≤ ζ / 8)
    (hratio_δ : (r_lip / (16 * (M : ℝ))) ^ d * (c_mid / 2) ≤
      (c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d / ((2 * ((5 * M + 2) * D0_n + D0_n) + 1 : ℕ) : ℝ) ^ d)
    (hη_split : ((c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d + (2 * α) * Cap ^ 2) * η ≤ c₃ / 8)
    (hη_deep : (c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d * η ≤ b_deep / (4 * (M : ℝ) ^ d))
    (hp_close : |g.p β γ x - pv g.reference α μ| ≤ 3 * ε_main)
    (hε_pair_le : (3 : ℝ) ^ d * phiInterC g / h + 2 * β * (((d : ℝ) + 3) ^ d) ^ 2 * Glue.oscillation g (γ * h) ≤ ε_main)
    (hblk_tot : C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h ≤ 3 * ε_main)
    (hCfish_le : g.K * (32 * (d : ℝ) * ((radiusSet d 1).card : ℝ) ^ 2 * (4 : ℝ) ^ (2 * d) *
      (5 * (R_sm / h)) ^ d * (5 * ((d : ℝ) + 3)) ^ d * (2 * (((5 * M + 2) * D0_n : ℕ) : ℝ) + 3) ^ d *
      (Kψ / ζ) ^ 2 * Kb ^ 2 * (B ^ 2 / R_sm ^ (d + 2))) / h ^ d ≤ c₃ / 32)
    (hT_ent_le : g.T * (κ * h ^ d + 1 + (3 : ℝ) ^ d * Real.log 2) / h ^ d + g.T / h ^ d ≤ c₃ / 8)
    (hκhd_Ck : 4 * ((d : ℝ) * Real.log 9 + Real.log 8) ≤ κ * h ^ d)
    (hκhd_ha : (d : ℝ) + (d : ℝ) * Real.log 5 + 2 ≤ κ * h ^ d / 2)
    (hB_tail : (d : ℝ) * Real.log 9 + (d : ℝ) * Real.log ((2 * ((5 * M + 2) * D0_n) + 1 : ℕ) : ℝ) + 1 +
      (((2 * ((5 * M + 2) * D0_n) + 1) ^ d : ℕ) : ℝ) * Real.log 2 + Real.log (4 / η) + κ * h ^ d / 2 ≤ η * B / 4)
    (hB_glob : Cap ^ 2 * Real.exp (-B / 2) ≤ ε₂_targ / 3)
    (hhid_bound : Cap ^ 2 * (2 * (5 : ℝ) ^ d * Real.exp ((d : ℝ) - κ * h ^ d / 2)) ≤ ε₂_targ / 3)
    (hh_cor_W : 2 * C_cor * (2 * (3 : ℝ) ^ d) / (c₃ / 16) + 1 ≤ h)
    (hh_cor_ν : 2 * C_cor / ((c₃ / 16) * c_iso) + 1 ≤ h)
    (hpatch_β : ∀ x x' : Site d, Near J x x' →
      ∃ (K : Finset (Site d)) (lam : ℝ),
        0 ≤ lam ∧ b_cn ≤ lam * K.card ∧
        K ⊆ Walls.cube x (D0 δ) ∧ K ⊆ Walls.cube x' (D0 δ) ∧
        ∀ w ∈ K, lam ≤ h ^ d * linkFactor g β γ h (w - x) ∧
          lam ≤ h ^ d * linkFactor g β γ h (w - x'))
    (hsb_all : ∀ {ν' n' : ℕ} [NeZero ν'] {Z : Type} [Fintype Z]
      (u : Canonical g (cube d ((ν' : ℝ) * h)) n') (Q : Z → Position d n' → ℝ)
      (hD : 0 ≤ (0 : ℝ)) (hQ : ∀ z, Outcome (Q z) 0)
      (sys : TorMeasuredSystem g β γ h x 0 u Q hD hQ C_cor),
      ∀ z, 0 < measProb u Q z → ∀ b : Block d ν',
        -pv g.reference α μ * h ^ d +
          c * h ^ d * measMean u Q z (fun y => min ((torDensity h b y - l) ^ 2) ((torDensity h b y - r) ^ 2)) -
          (C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h) * h ^ d ≤
        measKin u hD hQ z b + measPhi u Q z b / 2 - g.T * sys.S z {b} -
          x * measNum u Q z b - (β / 2) * h ^ d * measMean u Q z (fun y => (torDensity h b y) ^ 2))
    (hsys_fixed : ∀ (ν' : ℕ) [NeZero ν'], 2 * (⌈1 / (γ * h)⌉₊ + 4) < ν' →
      ∀ (n' : ℕ) (u : Canonical g (cube d ((ν' : ℝ) * h)) n')
        (Z : Type) [Fintype Z] [DecidableEq Z]
        (Q : Z → Position d n' → ℝ) (D : ℝ) (hD : 0 ≤ D) (hQ : ∀ z, Outcome (Q z) D),
        (∀ y, ∑ z, Q z y = 1) →
        (∀ z (π : Equiv.Perm (Fin n')) y, Q z (y ∘ π) = Q z y) →
        Nonempty (TorMeasuredSystem g β γ h x D u Q hD hQ C_cor))
    (hsplit_at : ∀ {ν' n' N : ℕ} [NeZero ν'],
      2 * ((5 * M + 2) * D0_n + D0_n) + 4 < ν' →
      4 * ((5 * M + 2) * D0_n + 1 + N) + 8 < ν' →
      2 * N + 2 < ν' →
      8 * R_sm + 4 * ((s_lip : ℝ) + 4) * h < (ν' : ℝ) * h →
      ∀ (u : Canonical g (cube d ((ν' : ℝ) * h)) n')
        (hsys : ∀ (cutD : ℕ) (D : ℝ) (hD : 0 ≤ D)
          (hQ : ∀ P_part, Outcome (torPartProb (ν := ν') (n := n') hd ψ B ζ l r R_sm h
            (Nat.mul_pos (by omega) (by omega) : 1 ≤ (5 * M + 2) * D0_n) N cutD P_part) D),
          Nonempty (TorMeasuredSystem g β γ h x D u
            (torPartProb (ν := ν') (n := n') hd ψ B ζ l r R_sm h
              (Nat.mul_pos (by omega) (by omega) : 1 ≤ (5 * M + 2) * D0_n) N cutD) hD hQ C_cor)),
        let R_w : ℕ := (5 * M + 2) * D0_n
        let hRw : 1 ≤ R_w := Nat.mul_pos (by omega) (by omega)
        let W : ℝ := labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
          (fun _ lbl => ((torVisWall lbl R_w N).card : ℝ))
        ∃ j₀ < M,
          let cutD := (5 * (M - j₀) - 2) * D0_n
          let Q := torPartProb (n := n') hd ψ B ζ l r R_sm h hRw N cutD
          ∃ (D : ℝ) (hD : 0 ≤ D) (hQ : ∀ P_part, Outcome (Q P_part) D),
            ∃ sys : TorMeasuredSystem g β γ h x D u Q hD hQ C_cor,
              let ε_pair : ℝ := (3 : ℝ) ^ d * phiInterC g / h + 2 * β * (((d : ℝ) + 3) ^ d) ^ 2 * Glue.oscillation g (γ * h)
              let tail_f : ℝ := (ν' : ℝ) ^ d * ∑ k ∈ Finset.Icc (N + 1) (ν' ^ d),
                ((9 : ℝ) ^ d) ^ k * (((2 * R_w + 1 : ℕ) : ℝ) ^ d * (k : ℝ)) *
                  ((2 : ℝ) ^ ((2 * R_w + 1) ^ d)) ^ k * Real.exp (-(η * B / 4) * (k : ℝ))
              let tail_H : ℝ := (ν' : ℝ) ^ d * ∑ k ∈ Finset.Icc (N + 1) (ν' ^ d),
                ((9 : ℝ) ^ d) ^ k * (1 + (κ * h ^ d) * (k : ℝ)) * Real.exp (-(κ * h ^ d) * (k : ℝ))
              let C_fish : ℝ := g.K * (32 * (d : ℝ) * ((radiusSet d 1).card : ℝ) ^ 2 * (4 : ℝ) ^ (2 * d) *
                (5 * (R_sm / h)) ^ d * (5 * ((d : ℝ) + 3)) ^ d * (2 * (R_w : ℝ) + 3) ^ d *
                (Kψ / ζ) ^ 2 * Kb ^ 2 * (B ^ 2 / R_sm ^ (d + 2)))
              let C_fΓ : ℝ := (c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d + β * Cap ^ 2
              phaseFreeEnergy (β := β) (γ := γ) (x := x) u Q hD hQ sys.S (fun P_part => P_part.A1) l +
              phaseFreeEnergy (β := β) (γ := γ) (x := x) u Q hD hQ sys.S (fun P_part => P_part.A2) r -
              pv g.reference α μ * h ^ d * (∑ P_part, measProb u Q P_part * (P_part.A0.card : ℝ)) +
              (2 * c₃ - C_fΓ * (η / 2) - (C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h + ε_pair) -
                C_fish / h ^ d - g.T * (κ * h ^ d + 1 + (3 : ℝ) ^ d * Real.log 2) / h ^ d) * h ^ d * W -
              C_fΓ * h ^ d * tail_f - g.T * Real.log 2 - g.T * tail_H ≤
              -u.payoff (wrapPot g β γ ((ν' : ℝ) * h)) x) :
    False := by
  classical
  let R_w : ℕ := (5 * M + 2) * D0_n
  have hRw_1 : 1 ≤ R_w := Nat.mul_pos (by omega) (by omega)
  have hRw2 : 2 ≤ R_w := by
    have : 7 ≤ 5 * M + 2 := by omega
    have := Nat.mul_le_mul this hD0_1; unfold R_w; omega
  have hr0 : 0 ≤ g.r := zero_le_one.trans g.short.one_le
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  have hhd_pos : 0 < h ^ d := pow_pos hh0 d
  have hζ0 : 0 < ζ := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hciso_pos : 0 < c_iso := by rw [hciso_eq]; positivity
  -- 1. Pick ν huge via near_optimal_canonical and wrapPressure_tendsto!
  have hreg : BoxRegular g (g.potential β γ) := gas_pressures lim β hγ
  have hev_can := near_optimal_canonical g hβ_pos hγ hreg hderiv (by positivity : 0 < ε / 8) hh0
  have hL_tend : Tendsto (fun ν : ℕ => (ν : ℝ) * h) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hh0
  have hev_wp : ∀ᶠ ν : ℕ in atTop, |wrapPressure g β γ x ((ν : ℝ) * h) - g.p β γ x| ≤ ε_main :=
    ((wrapPressure_tendsto g hβ_pos hγ hreg x).comp hL_tend).eventually
      (Metric.closedBall_mem_nhds _ hεmain_pos)
  have hev_expB := gap_ev_expB hd hκ_pos hh0 hε hCap hciso_pos
  have hev_log := gap_ev_log hd g hh0 hεmain_pos hc3 hciso_pos
  let ν_geom : ℕ := max 32 (max (2 * ((5 * M + 2) * D0_n + D0_n) + 5)
    (max (8 * (R_w + 1) + 20) (⌈8 * (R_sm / h) + 4 * ((s_lip : ℝ) + 4)⌉₊ + 2)))
  have hev_all := ((hev_can.and hev_wp).and (hev_expB.and hev_log)).and (eventually_ge_atTop ν_geom)
  obtain ⟨ν, ⟨⟨⟨n, u, hn_close, hu_opt⟩, hwp_close⟩, ⟨hexpB_lt, hlog_le⟩⟩, hν_ge⟩ := hev_all.exists
  haveI : NeZero ν := ⟨by have : 32 ≤ ν := le_trans (le_max_left _ _) hν_ge; omega⟩
  have hν_32 : 32 ≤ ν := le_trans (le_max_left _ _) hν_ge
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (show 0 < ν by omega)
  have hνd_pos : (0 : ℝ) < (ν : ℝ) ^ d := pow_pos hν_pos d
  have hν_big : 2 * ((5 * M + 2) * D0_n + D0_n) + 4 < ν := by
    have : 2 * ((5 * M + 2) * D0_n + D0_n) + 5 ≤ ν :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν_ge
    omega
  have hν_kac : 2 * (⌈1 / (γ * h)⌉₊ + 4) < ν := by omega
  have hν_D0 : 2 * D0 δ + 2 < ν := by
    have : D0 δ ≤ D0_n := by unfold D0; rw [← hγh]; exact hR_range_D0
    omega
  have hRν : R_w ≤ ν := by unfold R_w; omega
  have h2R_lip : 8 * R_sm + 4 * ((s_lip : ℝ) + 4) * h < (ν : ℝ) * h := by
    have h1 : (⌈8 * (R_sm / h) + 4 * ((s_lip : ℝ) + 4)⌉₊ : ℝ) + 2 ≤ (ν : ℝ) := by
      have : ⌈8 * (R_sm / h) + 4 * ((s_lip : ℝ) + 4)⌉₊ + 2 ≤ ν :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν_ge
      exact_mod_cast this
    have h2 : 8 * (R_sm / h) + 4 * ((s_lip : ℝ) + 4) < (ν : ℝ) := by
      linarith [Nat.le_ceil (8 * (R_sm / h) + 4 * ((s_lip : ℝ) + 4))]
    have h3 := mul_lt_mul_of_pos_right h2 hh0
    have heq : (8 * (R_sm / h) + 4 * ((s_lip : ℝ) + 4)) * h = 8 * R_sm + 4 * ((s_lip : ℝ) + 4) * h := by
      field_simp [hh0.ne']
    linarith
  have h2R : 2 * R_sm < (ν : ℝ) * h := by
    have : 0 ≤ 4 * ((s_lip : ℝ) + 4) * h := by positivity
    linarith
  -- 2. Total payment bound via trivial 1-outcome measurement!
  have hQ1 : ∀ _ : Unit, Outcome (fun _ : Position d n => (1 : ℝ)) 0 := fun _ =>
    ⟨contDiff_const, Or.inl fun _ => one_pos, fun _ => le_rfl, fun _ => by simp [fderiv_const]⟩
  obtain ⟨sys1⟩ := hsys_fixed ν hν_kac n u Unit (fun _ _ => (1 : ℝ)) 0 le_rfl hQ1
    (fun _ => by simp) (fun _ _ _ => rfl)
  have htot_pay := total_pay_bound (R_sm := R_sm) (B := B) (ζ := ζ) (ψ := ψ) hβ_pos hγ hh_r5 hγh1 hν_kac u hQ1 sys1
    (hsb_all u (fun _ _ => (1 : ℝ)) le_rfl hQ1 sys1)
  have hwt_eq : ((ν : ℝ) * h) ^ d * wrapPressure g β γ x ((ν : ℝ) * h) = wrapTot g β γ x ((ν : ℝ) * h) := by
    unfold wrapPressure
    have hL : (0 : ℝ) < ((ν : ℝ) * h) ^ d := pow_pos (mul_pos hν_pos hh0) d
    field_simp [hL.ne']
  have hu_gap : wrapTot g β γ x ((ν : ℝ) * h) - u.payoff (wrapPot g β γ ((ν : ℝ) * h)) x ≤
      2 * g.T * Real.log (Canonical.scale d * ((ν : ℝ) * h) ^ d) + 2 := by linarith [hu_opt, hwt_eq]
  have hpv_wp : pv g.reference α μ - wrapPressure g β γ x ((ν : ℝ) * h) ≤ 4 * ε_main := by
    have h1 := (abs_le.mp hp_close).1
    have h2 := (abs_le.mp hwp_close).1
    linarith
  have hE_pay_le : labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
      (fun y _ => ∑ b : Block d ν, torPay g β γ h l r c (fun a => torDensity h a y) b) ≤ ε_W_targ * (ν : ℝ) ^ d := by
    have hgap_div : (wrapTot g β γ x ((ν : ℝ) * h) - u.payoff (wrapPot g β γ ((ν : ℝ) * h)) x) / h ^ d ≤
        ε_main * (ν : ℝ) ^ d := by
      rw [div_le_iff₀ hhd_pos]
      have hTlog : 0 ≤ g.T * Real.log 2 := mul_nonneg g.temp_nonneg (Real.log_nonneg (by norm_num))
      have h1 := hlog_le.trans (min_le_left _ _)
      linarith
    have hsum_coeff : pv g.reference α μ - wrapPressure g β γ x ((ν : ℝ) * h) +
        C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h +
        ((3 : ℝ) ^ d * phiInterC g / h + 2 * β * (((d : ℝ) + 3) ^ d) ^ 2 * Glue.oscillation g (γ * h)) ≤ 8 * ε_main := by
      linarith only [hpv_wp, hblk_tot, hε_pair_le]
    have h1 := mul_le_mul_of_nonneg_right hsum_coeff hνd_pos.le
    have h2 := mul_le_mul_of_nonneg_right hεm9 hνd_pos.le
    linarith only [htot_pay, hgap_div, h1, h2]
  -- 3. Case A vs Case B!
  let σ : ℕ → ℝ := fun k => labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
    (fun _ lbl => ((torVisWall lbl R_w k).card : ℝ)) / (ν : ℝ) ^ d
  let S_hit : Finset ℕ := (Finset.Icc 1 (ν / 8)).filter fun k => Real.exp (-(κ * h ^ d / 2) * (k : ℝ)) ≤ σ k
  by_cases hCaseA : S_hit.Nonempty
  · let N_th : ℕ := S_hit.min' hCaseA
    have hN_mem : N_th ∈ S_hit := Finset.min'_mem S_hit hCaseA
    have hN_Icc : N_th ∈ Finset.Icc 1 (ν / 8) := (Finset.mem_filter.mp hN_mem).1
    have hN_le : N_th ≤ ν / 8 := (Finset.mem_Icc.mp hN_Icc).2
    have hN_hit : Real.exp (-(κ * h ^ d / 2) * (N_th : ℝ)) ≤ σ N_th := (Finset.mem_filter.mp hN_mem).2
    have hN_lt : ∀ k ∈ Finset.Icc 1 (N_th - 1), σ k < Real.exp (-(κ * h ^ d / 2) * (k : ℝ)) := by
      intro k hk; by_contra! hge
      have hmem : k ∈ S_hit := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        le_trans (Finset.mem_Icc.mp hk).2 ((Nat.sub_le N_th 1).trans hN_le)⟩, hge⟩
      have hle : N_th ≤ k := Finset.min'_le S_hit k hmem
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2 : k ≤ N_th - 1 := (Finset.mem_Icc.mp hk).2
      omega
    have hν_charge : 4 * ((5 * M + 2) * D0_n + 1 + N_th) + 8 < ν := by
      have h1 : 8 * (R_w + 1) + 20 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν_ge
      have hN8 : 8 * N_th ≤ ν := by
        have := (Nat.le_div_iff_mul_le (by norm_num)).mp hN_le; omega
      unfold R_w at h1; omega
    have hNν : 2 * N_th + 2 < ν := by omega
    have hsys_prov : ∀ (cutD : ℕ) (D : ℝ) (hD : 0 ≤ D)
        (hQ : ∀ P_part, Outcome (torPartProb (ν := ν) (n := n) hd ψ B ζ l r R_sm h hRw_1 N_th cutD P_part) D),
        Nonempty (TorMeasuredSystem g β γ h x D u
          (torPartProb (ν := ν) (n := n) hd ψ B ζ l r R_sm h hRw_1 N_th cutD) hD hQ C_cor) :=
      fun cutD D hD hQ => hsys_fixed ν hν_kac n u (TorPartition d ν) _ D hD hQ
        (torPartProb_sum hd ψ B ζ l r R_sm h hRw_1 N_th cutD)
        (torPartProb_symm hd ψ B ζ l r R_sm h hRw_1 N_th cutD)
    obtain ⟨j₀, hj₀, D, hD, hQ, sys, hsplit_ineq⟩ :=
      hsplit_at hν_big hν_charge hNν h2R_lip u hsys_prov
    have hW_ge_exp : (ν : ℝ) ^ d * Real.exp (-(κ * h ^ d / 2) * (N_th : ℝ)) ≤
        labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
          (fun _ lbl => ((torVisWall lbl R_w N_th).card : ℝ)) := by
      have := (le_div_iff₀ hνd_pos).mp hN_hit; linarith
    have htail_f_le : (ν : ℝ) ^ d * ∑ k ∈ Finset.Icc (N_th + 1) (ν ^ d),
        ((9 : ℝ) ^ d) ^ k * (((2 * R_w + 1 : ℕ) : ℝ) ^ d * (k : ℝ)) *
          ((2 : ℝ) ^ ((2 * R_w + 1) ^ d)) ^ k * Real.exp (-(η * B / 4) * (k : ℝ)) ≤
        (η / 2) * labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
          (fun _ lbl => ((torVisWall lbl R_w N_th).card : ℝ)) := by
      have hf := false_tail_le d R_w hη_pos hη_le1 (by positivity : 0 ≤ κ * h ^ d) hB_tail N_th (ν ^ d)
      calc _ ≤ (ν : ℝ) ^ d * ((η / 2) * Real.exp (-(κ * h ^ d / 2) * (N_th : ℝ))) :=
            mul_le_mul_of_nonneg_left hf hνd_pos.le
        _ = (η / 2) * ((ν : ℝ) ^ d * Real.exp (-(κ * h ^ d / 2) * (N_th : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hW_ge_exp (by positivity)
    have htail_H_le : (ν : ℝ) ^ d * ∑ k ∈ Finset.Icc (N_th + 1) (ν ^ d),
        ((9 : ℝ) ^ d) ^ k * (1 + (κ * h ^ d) * (k : ℝ)) * Real.exp (-(κ * h ^ d) * (k : ℝ)) ≤
        labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
          (fun _ lbl => ((torVisWall lbl R_w N_th).card : ℝ)) :=
      (mul_le_mul_of_nonneg_left (entropy_tail_le d hκhd_Ck N_th (ν ^ d)) hνd_pos.le).trans hW_ge_exp
    have hW_small := gap_caseA_wall_small hd g hψ hβ_pos hγ hh_r5 hγh1 hγh hR_2h hlr hζ hc hbcn
      hcmid hcmid_eq hbdeep hbdeep_eq hB_nn hη_pos hKb hM hD0_1 hR_range_D0 hRJ hs1 hsJ
      hν_big hNν h2R_lip hsm_lip_h hpatch_β hratio_δ hη_deep u hE_pay_le hEw2 htail_f_le
    have hcutR : (5 * (M - j₀) - 2) * D0_n ≤ R_w := by
      have : 5 * (M - j₀) - 2 ≤ 5 * M + 2 := by omega
      exact Nat.mul_le_mul_right D0_n this
    obtain ⟨hvar1, hvar2⟩ := gap_var_of_thresh hd g hψ hβ_pos hγ hh_r5 hγh hR_2h hlr hζ hc hbcn
      hB_nn hKb hRw_1 hRw2 hRν hcutR h2R hRJ hν_D0 hsm_cl hpatch_β u hQ hCap_eq hC2_eq hC2_pos
      hκhd_ha hE_pay_le hEw1 hhid_bound hB_glob hN_lt
    exact gap_caseA_contra hd (by omega) g hψ hα hβ_pos hβ_hi hγ hh_r5 hγh1 hγh hlr hζ hε
      hm_lo hm_hi hn_close hc3 hCcor_pos hCap hCap_eq hcmid hη_pos hεmain_pos hε₂_targ hAglu_pos
      hcθ_eq hciso_eq hAglu_ge hε₂_le1 hε₂_le2 hε₂_le3 hεm_le1 hεm_le2 hM hj₀ hD0_1 hR_range_D0 hRν
      hν_kac u hD hQ sys hvar1 hvar2 hW_small htail_f_le htail_H_le hsplit_ineq hpv_wp hu_gap
      hε_pair_le hblk_tot hη_split hCfish_le hT_ent_le hh_cor_W hh_cor_ν (hlog_le.trans (min_le_right _ _))
  · let N_th : ℕ := ν / 8
    have hN_lt : ∀ k ∈ Finset.Icc 1 (N_th - 1), σ k < Real.exp (-(κ * h ^ d / 2) * (k : ℝ)) := by
      intro k hk; by_contra! hge
      exact hCaseA ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        le_trans (Finset.mem_Icc.mp hk).2 (by omega)⟩, hge⟩⟩
    have hN_top : σ N_th < Real.exp (-(κ * h ^ d / 2) * (N_th : ℝ)) := by
      by_contra! hge
      exact hCaseA ⟨N_th, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by unfold N_th; omega, le_rfl⟩, hge⟩⟩
    have hcutR : D0_n ≤ R_w := by
      have : 1 ≤ 5 * M + 2 := by omega
      have := Nat.mul_le_mul_right D0_n this; unfold R_w; linarith
    obtain ⟨D, hD, hQ⟩ := torPartProb_outcome (ν := ν) (n := n) hd hψ hB_nn hζ0 hR_2h hh1 h2R hRw_1 N_th D0_n
    obtain ⟨hvar1, hvar2⟩ := gap_var_of_thresh hd g hψ hβ_pos hγ hh_r5 hγh hR_2h hlr hζ hc hbcn
      hB_nn hKb hRw_1 hRw2 hRν hcutR h2R hRJ hν_D0 hsm_cl hpatch_β u hQ hCap_eq hC2_eq hC2_pos
      hκhd_ha hE_pay_le hEw1 hhid_bound hB_glob hN_lt
    let W_B : ℝ := labelMean (R_sm := R_sm) (B := B) (ζ := ζ) (l := l) (r := r) u ψ
      (fun _ lbl => ((torVisWall lbl R_w N_th).card : ℝ))
    have hWB_lt : W_B < (ν : ℝ) ^ d * Real.exp (-(κ * h ^ d / 2) * (N_th : ℝ)) := by
      have := (div_lt_iff₀ hνd_pos).mp hN_top; linarith
    have hWB_small : W_B / (ν : ℝ) ^ d ≤ (1 / 4) * (ε / (8 * ((((d : ℝ) + 3) ^ d + max |l| |r|) + 1))) := by
      rw [← hCap_eq, div_le_iff₀ hνd_pos]
      exact (hWB_lt.trans (hexpB_lt.trans_le (min_le_left _ _))).le
    obtain ⟨_, _, hWB_iso⟩ := markov_iso_and_fractions hd (by omega) hψ hh1 hζ0 hlr hε hm_lo hm_hi
      hn_close hRw_1 u hQ hvar1 hvar2 (by linarith) hWB_small
    have hWB_contra : W_B < c_iso * (ν : ℝ) ^ (d - 1) := hWB_lt.trans (hexpB_lt.trans_le (min_le_right _ _))
    rw [hciso_eq] at hWB_contra
    linarith

private lemma gap_delta_ratio {d M : ℕ} {t_box c_lip c_mid C_sm ζ δ : ℝ}
    (hM : 1 ≤ M) (ht_pos : 0 < t_box) (hclip_pos : 0 < c_lip) (hcmid : 0 < c_mid)
    (hCsm_nn : 0 ≤ C_sm) (hζ0 : 0 < ζ) (hδ_pos : 0 < δ)
    (hδ_16 : δ ≤ 1 / 16) (hδ_clip : δ ≤ c_lip / 16) (hδ_csm : δ ≤ t_box * ζ / (32 * (C_sm + 1)))
    (hclip_eq : c_lip = (ζ / (16 * (2 * C_sm + 1))) * (t_box / 2)) :
    let J : ℕ := ⌊t_box / δ⌋₊
    let s_lip : ℕ := ⌊c_lip / δ⌋₊ - 2
    let D0_n : ℕ := max (⌈1 / δ⌉₊ + 2) (s_lip + J)
    let r_lip : ℝ := c_lip / (4 * (1 + t_box + c_lip))
    (1 ≤ s_lip) ∧ (1 ≤ D0_n) ∧ (⌈1 / δ⌉₊ + 2 ≤ D0_n) ∧ (s_lip + J ≤ D0_n) ∧
    (C_sm * (2 * δ / t_box) ≤ ζ) ∧
    (2 * C_sm * ((2 + (s_lip : ℝ)) * (2 * δ / t_box)) ≤ ζ / 8) ∧
    ((r_lip / (16 * (M : ℝ))) ^ d * (c_mid / 2) ≤
      (c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d / ((2 * ((5 * M + 2) * D0_n + D0_n) + 1 : ℕ) : ℝ) ^ d) := by
  intro J s_lip D0_n r_lip
  have h16_r : (16 : ℝ) ≤ c_lip / δ := (le_div_iff₀ hδ_pos).mpr (by linarith)
  have h16_fl : 16 ≤ ⌊c_lip / δ⌋₊ := Nat.le_floor h16_r
  have hs1 : 1 ≤ s_lip := by unfold s_lip; omega
  have hD0_1 : 1 ≤ D0_n := le_trans (by omega) (le_max_left _ _)
  have hR_range_D0 : ⌈1 / δ⌉₊ + 2 ≤ D0_n := le_max_left _ _
  have hsJ_D0 : s_lip + J ≤ D0_n := le_max_right _ _
  have hsm_close_δ : C_sm * (2 * δ / t_box) ≤ ζ := by
    have h1 : δ * (32 * (C_sm + 1)) ≤ t_box * ζ := (le_div_iff₀ (by positivity)).mp hδ_csm
    have h2 : C_sm * (2 * δ) ≤ t_box * ζ := by nlinarith
    exact (mul_div_assoc C_sm (2 * δ) t_box).symm ▸ (div_le_iff₀ ht_pos).mpr (by linarith)
  have hsm_lip_δ : 2 * C_sm * ((2 + (s_lip : ℝ)) * (2 * δ / t_box)) ≤ ζ / 8 := by
    have hs_le : 2 + (s_lip : ℝ) ≤ c_lip / δ := by
      have hfl : (⌊c_lip / δ⌋₊ : ℝ) ≤ c_lip / δ := Nat.floor_le (by positivity)
      have heq : 2 + (s_lip : ℝ) = (⌊c_lip / δ⌋₊ : ℝ) := by unfold s_lip; rw [Nat.cast_sub (by omega)]; norm_num
      linarith
    have hmul : (2 + (s_lip : ℝ)) * (2 * δ / t_box) ≤ (c_lip / δ) * (2 * δ / t_box) :=
      mul_le_mul_of_nonneg_right hs_le (by positivity)
    have hsimp : (c_lip / δ) * (2 * δ / t_box) = ζ / (16 * (2 * C_sm + 1)) := by
      rw [hclip_eq]; field_simp [hδ_pos.ne', ht_pos.ne']
    have h1 : 2 * C_sm * ((2 + (s_lip : ℝ)) * (2 * δ / t_box)) ≤ 2 * C_sm * (ζ / (16 * (2 * C_sm + 1))) :=
      mul_le_mul_of_nonneg_left (hmul.trans_eq hsimp) (by positivity)
    have h2 : 2 * C_sm * (ζ / (16 * (2 * C_sm + 1))) ≤ ζ / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact h1.trans h2
  have hratio_δ : (r_lip / (16 * (M : ℝ))) ^ d * (c_mid / 2) ≤
      (c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d / ((2 * ((5 * M + 2) * D0_n + D0_n) + 1 : ℕ) : ℝ) ^ d := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hs_lo : c_lip / (2 * δ) ≤ (s_lip : ℝ) := by
      have hgt : c_lip / δ - 1 < (⌊c_lip / δ⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (c_lip / δ)]
      have heq : (s_lip : ℝ) = (⌊c_lip / δ⌋₊ : ℝ) - 2 := by unfold s_lip; rw [Nat.cast_sub (by omega)]; norm_num
      have : c_lip / (2 * δ) = (c_lip / δ) / 2 := by ring
      linarith
    have hD0_hi : (D0_n : ℝ) ≤ 2 * (1 + t_box + c_lip) / δ := by
      unfold D0_n; rw [Nat.cast_max]; refine max_le ?_ ?_
      · push_cast
        have hlt : (⌈1 / δ⌉₊ : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
        have h3 : (3 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ_pos).mpr (by linarith)
        have h2eq : 2 / δ = 2 * (1 / δ) := by ring
        have h2 : 2 / δ ≤ 2 * (1 + t_box + c_lip) / δ := div_le_div_of_nonneg_right (by linarith) hδ_pos.le
        linarith
      · push_cast
        have hs' : (s_lip : ℝ) ≤ c_lip / δ := by
          have hfl : (⌊c_lip / δ⌋₊ : ℝ) ≤ c_lip / δ := Nat.floor_le (by positivity)
          unfold s_lip; rw [Nat.cast_sub (by omega)]; norm_num; linarith
        have hJ' : (J : ℝ) ≤ t_box / δ := Nat.floor_le (by positivity)
        have : (s_lip : ℝ) + (J : ℝ) ≤ (t_box + c_lip) / δ := by rw [add_div]; linarith
        have : (t_box + c_lip) / δ ≤ 2 * (1 + t_box + c_lip) / δ := div_le_div_of_nonneg_right (by linarith) hδ_pos.le
        linarith
    have hbase : r_lip / (16 * (M : ℝ)) ≤
        ((2 * s_lip + 1 : ℕ) : ℝ) / ((2 * ((5 * M + 2) * D0_n + D0_n) + 1 : ℕ) : ℝ) := by
      have hden_pos : (0 : ℝ) < ((2 * ((5 * M + 2) * D0_n + D0_n) + 1 : ℕ) : ℝ) := by positivity
      have hden_le : ((2 * ((5 * M + 2) * D0_n + D0_n) + 1 : ℕ) : ℝ) ≤
          64 * (M : ℝ) * (1 + t_box + c_lip) / δ := by
        push_cast
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        have h1δ : (1 : ℝ) ≤ (1 + t_box + c_lip) / δ := by rw [le_div_iff₀ hδ_pos]; linarith
        have h53 : (2 * ((5 * (M : ℝ) + 2) * (D0_n : ℝ) + (D0_n : ℝ)) : ℝ) =
            (10 * (M : ℝ) + 6) * (D0_n : ℝ) := by ring
        have h16M : 10 * (M : ℝ) + 6 ≤ 16 * (M : ℝ) := by linarith
        have hmul := mul_le_mul h16M hD0_hi (Nat.cast_nonneg _) (by positivity)
        have h16_2 : 16 * (M : ℝ) * (2 * (1 + t_box + c_lip) / δ) =
            32 * (M : ℝ) * (1 + t_box + c_lip) / δ := by ring
        have h1_le : (1 : ℝ) ≤ 32 * (M : ℝ) * (1 + t_box + c_lip) / δ := by
          have : (1 : ℝ) * 1 ≤ (32 * (M : ℝ)) * ((1 + t_box + c_lip) / δ) :=
            mul_le_mul (by linarith) h1δ zero_le_one (by positivity)
          linarith [show (32 * (M : ℝ)) * ((1 + t_box + c_lip) / δ) = 32 * (M : ℝ) * (1 + t_box + c_lip) / δ by ring]
        have h64 : 64 * (M : ℝ) * (1 + t_box + c_lip) / δ = 2 * (32 * (M : ℝ) * (1 + t_box + c_lip) / δ) := by ring
        linarith
      have hnum_ge : c_lip / δ ≤ ((2 * s_lip + 1 : ℕ) : ℝ) := by
        push_cast; linarith [show 2 * (c_lip / (2 * δ)) = c_lip / δ by ring]
      have hrlip_eq : r_lip / (16 * (M : ℝ)) = (c_lip / δ) / (64 * (M : ℝ) * (1 + t_box + c_lip) / δ) := by
        unfold r_lip; field_simp [hM_pos.ne', hδ_pos.ne']; ring
      rw [hrlip_eq]
      exact (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le).trans
        (div_le_div_of_nonneg_right hnum_ge hden_pos.le)
    calc (r_lip / (16 * (M : ℝ))) ^ d * (c_mid / 2)
        ≤ (((2 * s_lip + 1 : ℕ) : ℝ) / ((2 * ((5 * M + 2) * D0_n + D0_n) + 1 : ℕ) : ℝ)) ^ d * (c_mid / 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase d) (by positivity)
      _ = ((2 * s_lip + 1 : ℕ) : ℝ) ^ d / ((2 * ((5 * M + 2) * D0_n + D0_n) + 1 : ℕ) : ℝ) ^ d * (c_mid / 2) := by
          rw [div_pow]
      _ = (c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d / ((2 * ((5 * M + 2) * D0_n + D0_n) + 1 : ℕ) : ℝ) ^ d := by
          ring
  exact ⟨hs1, hD0_1, hR_range_D0, hsJ_D0, hsm_close_δ, hsm_lip_δ, hratio_δ⟩

/-! ## Step 4: Proposition 6.1 (`forbidden_slopes_of_system`) -/

set_option maxHeartbeats 600000 in
/-- **Proposition 6.1 (Forbidden slopes)** on any `Gas d` (`d ≥ 2`) equipped with a uniform
`TorMeasuredSystem` provider, `ThermalLimit`, `ThermalReference`, and `LocalApproximation`. -/
theorem forbidden_slopes_of_system (g : Gas d)
    (lim : Published.ThermalLimit g) (ref : Published.ThermalReference g)
    (approx : LocalApproximation g.reference g.p)
    (hsys_all : ∀ M_bnd : ℝ, 0 < M_bnd → ∃ C_cor > 0,
      ∀ (β x : ℝ), 0 < β → β ≤ M_bnd → |x| ≤ M_bnd →
      ∀ (γ h : ℝ), 0 < γ → g.r + 5 ≤ h → γ * h ≤ 1 →
      ∀ (ν : ℕ) [NeZero ν], 2 * (⌈1 / (γ * h)⌉₊ + 4) < ν → ∀ (n : ℕ) (u : Canonical g (cube d ((ν : ℝ) * h)) n)
        (Z : Type) [Fintype Z] [DecidableEq Z]
        (Q : Z → Position d n → ℝ) (D : ℝ) (hD : 0 ≤ D) (hQ : ∀ z, Outcome (Q z) D),
        (∀ y, ∑ z, Q z y = 1) →
        (∀ z (π : Equiv.Perm (Fin n)) y, Q z (y ∘ π) = Q z y) →
        Nonempty (TorMeasuredSystem g β γ h x D u Q hD hQ C_cor)) :
    ForbiddenSlopes g.reference g.p := by
  classical
  have hd : 2 ≤ d := g.dim
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hr0 : 0 ≤ g.r := zero_le_one.trans g.short.one_le
  have had : Admissible g.reference (closePacking d) := reference_domain (strict_trials g) ref
  intro α hα μ l r hk ε hε
  obtain ⟨-, hlr, -, -⟩ := scalarBasic _ _ had _ _ _ _ hk.toKinkWith
  -- 1. Universal splitting constants from Proposition 5.1 (tor_splitting)!
  let ψ : ℝ → ℝ := fun s => Real.smoothTransition (s - 1)
  have hψ : IsCutoff ψ := isCutoff_smoothTransition
  obtain ⟨Kψ, hKψ0, hKψ⟩ := hψ.exists_bound
  obtain ⟨Kb, hKb0, hKb⟩ := bump1D_deriv_bound
  let ζ : ℝ := (r - l) / 16
  have hζ0 : 0 < ζ := by unfold ζ; linarith
  let C_sm : ℝ := ((radiusSet d 1).card : ℝ) * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d
  have hCsm_nn : 0 ≤ C_sm := by unfold C_sm; positivity
  let r_lip_fn : ℝ → ℝ := fun t =>
    let c_l := (ζ / (16 * (2 * C_sm + 1))) * (t / 2)
    c_l / (4 * (1 + t + c_l))
  have hrlip_fn : ∀ t > 0, 0 < r_lip_fn t := fun t ht => by
    unfold r_lip_fn; dsimp only; positivity
  obtain ⟨c, c₃, t_box, b_cn, C_blk, Lc, c_mid, Cap, C_pay, C₂, M,
    hc, hc3, ht_pos, ht_le, hbcn, hCblk, hLc, hcmid, hCap, hCpay, hC2, hM,
    hCap_eq, hcmid_eq, hC2_eq, hsb_all, hpatch_all, hsplit⟩ :=
    tor_splitting g hd lim ref hα hk hlr r_lip_fn hrlip_fn
  let M_bnd : ℝ := 2 * α + |μ| + 2
  obtain ⟨C_cor, hCcor_pos, hsys_M⟩ := hsys_all M_bnd (by unfold M_bnd; positivity)
  let M₀ : ℝ := ((d : ℝ) + 3) ^ d
  let κ : ℝ := c₃ / (16 * (1 + g.T))
  have hκ_pos : 0 < κ := by unfold κ; have := g.temp_nonneg; positivity
  let c_θ : ℝ := ε / (4 * (r - l))
  have hcθ_pos : 0 < c_θ := by unfold c_θ; positivity
  let c_iso : ℝ := ε ^ 2 / (8 * (d : ℝ) * (r - l) ^ 2)
  have hciso_pos : 0 < c_iso := by unfold c_iso; positivity
  let c_lip : ℝ := (ζ / (16 * (2 * C_sm + 1))) * (t_box / 2)
  have hclip_pos : 0 < c_lip := by unfold c_lip; positivity
  let r_lip : ℝ := r_lip_fn t_box
  have hrlip_pos : 0 < r_lip := hrlip_fn t_box ht_pos
  let b_deep : ℝ := (c_mid / 2) * (r_lip / 16 : ℝ) ^ d
  have hbdeep : 0 < b_deep := by unfold b_deep; positivity
  let A_glu : ℝ := (2 / c_θ) * (2 * α * (Cap + 1) + 2) + 1
  have hAglu_pos : 0 < A_glu := by unfold A_glu; positivity
  let ε₂_targ : ℝ := min ((c₃ / (32 * A_glu)) ^ 2) (min (1 / 2) ((1 / 8) * (ε / 8) ^ 2))
  have hε₂_targ : 0 < ε₂_targ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  let ε_W_targ : ℝ := min (ε₂_targ / (6 * C₂))
    ((b_deep / (2 * (M : ℝ) ^ d)) * ((1 / 4) * (ε / (8 * (Cap + 1)))))
  have hεW_targ : 0 < ε_W_targ := lt_min (by positivity) (by positivity)
  let ε_main : ℝ := min (c₃ / 64) (min (ε_W_targ / 9) (c₃ / (32 * A_glu)))
  have hεmain_pos : 0 < ε_main := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  -- 2. Choose δ > 0 small enough!
  have hosc_ev : ∀ᶠ δ' in 𝓝[>] (0 : ℝ), Glue.oscillation g δ' < (ε_main / 2) / (2 * (2 * α) * M₀ ^ 2 + 1) :=
    (oscillation_limit g).eventually (gt_mem_nhds (by positivity))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hosc_ev)
  let δ : ℝ := min (min (t_box / 4) (1 / 16)) (min (δ₁ / 2) (min (c_lip / 16) (t_box * ζ / (32 * (C_sm + 1)))))
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by norm_num))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hδ_t4 : δ ≤ t_box / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_16 : δ ≤ 1 / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le : δ ≤ min (t_box / 2) (1 / 2) := le_min (by linarith) (by linarith)
  have hδ_osc : 2 * (2 * α) * M₀ ^ 2 * Glue.oscillation g δ ≤ ε_main / 2 := by
    have hmem : δ ∈ Ioi (0 : ℝ) := hδ_pos
    have hdist : dist δ 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      have : δ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hlt := hδ₁ hdist hmem
    have hden : 0 < 2 * (2 * α) * M₀ ^ 2 + 1 := by positivity
    have h1 := (lt_div_iff₀ hden).mp hlt
    have hosc_nn : 0 ≤ Glue.oscillation g δ :=
      sub_nonneg.mpr (integral_mono (step_int g.long hδ_pos (by linarith) false)
        (step_int g.long hδ_pos (by linarith) true) (step_le g hδ_pos))
    nlinarith
  have hδ_clip : δ ≤ c_lip / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_csm : δ ≤ t_box * ζ / (32 * (C_sm + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let J : ℕ := ⌊t_box / δ⌋₊
  let s_lip : ℕ := ⌊c_lip / δ⌋₊ - 2
  let D0_n : ℕ := max (⌈1 / δ⌉₊ + 2) (s_lip + J)
  let R_w : ℕ := (5 * M + 2) * D0_n
  obtain ⟨hs1, hD0_1, hR_range_D0, hsJ_D0, hsm_close_δ, hsm_lip_δ, hratio_δ⟩ :=
    gap_delta_ratio (d := d) hM ht_pos hclip_pos hcmid hCsm_nn hζ0 hδ_pos hδ_16 hδ_clip hδ_csm rfl
  -- 3. Choose η > 0 small enough!
  let C_f_deep : ℝ := (c_mid / 2) * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d
  let C_fΓ_max : ℝ := C_f_deep + (2 * α) * Cap ^ 2
  let η : ℝ := min 1 (min (c₃ / (8 * (C_fΓ_max + 1))) (b_deep / (4 * (M : ℝ) ^ d * (C_f_deep + 1))))
  have hη_pos : 0 < η := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_split : C_fΓ_max * η ≤ c₃ / 8 := by
    have h1 : η ≤ c₃ / (8 * (C_fΓ_max + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : η * (8 * (C_fΓ_max + 1)) ≤ c₃ := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  have hη_deep : C_f_deep * η ≤ b_deep / (4 * (M : ℝ) ^ d) := by
    have h1 : η ≤ b_deep / (4 * (M : ℝ) ^ d * (C_f_deep + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : η * (4 * (M : ℝ) ^ d * (C_f_deep + 1)) ≤ b_deep := (le_div_iff₀ (by positivity)).mp h1
    have hM_pos : (0 : ℝ) < (M : ℝ) ^ d := by exact_mod_cast pow_pos (show 0 < M by omega) d
    rw [le_div_iff₀ (by positivity)]; nlinarith
  -- 4. Choose τ > 0, s > 0, γ₀ > 0!
  let Rcp : ℝ := closePacking d
  have hRcp_nn : 0 ≤ Rcp := closePacking_pos d |>.le
  let τ : ℝ := min 1 (min (ε_main / (C_blk + 1)) (ε_main / (Rcp + 1)))
  let s : ℝ := min 1 (min (α / 2) (min (ε_main / (C_blk + 1)) (ε_main / (Rcp ^ 2 + 1))))
  have hτ_pos : 0 < τ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hs_pos : 0 < s := lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  obtain ⟨γ₁, hγ₁_pos, happrox⟩ := approx α hα μ ε_main hεmain_pos
  let h_min_1 : ℝ := max (g.r + 5) (max ((3 : ℝ) ^ d * phiInterC g / (ε_main / 2) + 1)
    ((C_blk + C_cor * (1 + Lc)) / ε_main + 1))
  let h_min_2 : ℝ := max (2 * C_cor * (2 * (3 : ℝ) ^ d) / (c₃ / 16) + 1)
    (2 * C_cor / ((c₃ / 16) * c_iso) + 1)
  let h_min_3 : ℝ := max ((g.T * (1 + (3 : ℝ) ^ d * Real.log 2) + g.T) / (c₃ / 32) + 1)
    ((4 * ((d : ℝ) * Real.log 9 + Real.log 8) + 2 * ((d : ℝ) + (d : ℝ) * Real.log 5 + 2) +
      2 * (Real.log (2 * (5 : ℝ) ^ d * (Cap ^ 2 + 1) / (ε₂_targ / 3) + 1) + (d : ℝ))) / κ + 1)
  let h_min : ℝ := max 2 (max h_min_1 (max h_min_2 h_min_3))
  have hhmin_pos : 0 < h_min := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let C_fish_lin : ℝ := g.K * (32 * (d : ℝ) * ((radiusSet d 1).card : ℝ) ^ 2 * (4 : ℝ) ^ (2 * d) *
    (5 * (t_box / (2 * δ))) ^ d * (5 * ((d : ℝ) + 3)) ^ d * (2 * (R_w : ℝ) + 3) ^ d *
    (Kψ / ζ) ^ 2 * Kb ^ 2) / ((t_box / 2) ^ (d + 2) * δ ^ d)
  have hCfish_nn : 0 ≤ C_fish_lin := by unfold C_fish_lin; have := g.kinetic_pos; positivity
  let A_f_log : ℝ := (d : ℝ) * Real.log 9 + (d : ℝ) * Real.log ((2 * R_w + 1 : ℕ) : ℝ) + 1 +
    (((2 * R_w + 1) ^ d : ℕ) : ℝ) * Real.log 2 + Real.log (4 / η)
  let B_min_sqrt : ℝ := max (4 * δ ^ d * (|A_f_log| + κ + 1) / η)
    (2 * δ ^ d * (Real.log ((Cap ^ 2 + 1) / (ε₂_targ / 3) + 1) + 1))
  have hBmin_pos : 0 < B_min_sqrt := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let γ₀ : ℝ := min (min γ₁ (δ / h_min)) (min ((c₃ / 32) / (C_fish_lin + 1)) (1 / (B_min_sqrt + 1) ^ 2))
  have hγ₀_pos : 0 < γ₀ := lt_min (lt_min hγ₁_pos (by positivity)) (lt_min (by positivity) (by positivity))
  refine ⟨τ, hτ_pos, s, hs_pos, γ₀, hγ₀_pos, ?_⟩
  -- 5. Verify all inequalities at fixed γ ≤ γ₀ and delegate to gap_at_fixed_gamma!
  intro γ hγ hγ_le β hβs x hxτ m hderiv hm_mem
  have hβ_lo : α / 2 ≤ β := by
    have h1 := (abs_le.mp hβs).1
    have h2 : s ≤ α / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hβ_hi : β ≤ 2 * α := by
    have h1 := (abs_le.mp hβs).2
    have h2 : s ≤ α / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hβ_pos : 0 < β := by linarith
  have hβ_Mbnd : β ≤ M_bnd := by unfold M_bnd; linarith [abs_nonneg μ]
  have hx_Mbnd : |x| ≤ M_bnd := by
    have h1 : |x - μ| ≤ 1 := hxτ.trans (min_le_left _ _)
    have h2 := abs_sub_le x μ 0; rw [sub_zero, sub_zero] at h2
    unfold M_bnd; linarith
  let h : ℝ := δ / γ
  let R_sm : ℝ := (t_box / 2) / γ
  let B : ℝ := (1 / γ) ^ d / Real.sqrt γ
  have hh_ge_min : h_min ≤ h := by
    have h1 : γ ≤ δ / h_min := hγ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    exact (le_div_iff₀ hγ).mpr (by linarith [(le_div_iff₀ hhmin_pos).mp h1])
  have hh2 : 2 ≤ h := (le_max_left _ _).trans hh_ge_min
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  have hhd_pos : 0 < h ^ d := pow_pos hh0 d
  have hhd_ge_h : h ≤ h ^ d := (pow_one h).symm.trans_le (pow_le_pow_right₀ hh1 (by omega))
  have hh_r5 : g.r + 5 ≤ h := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hh_ge_min)
  have hγh : γ * h = δ := by unfold h; field_simp [hγ.ne']
  have hγh1 : γ * h ≤ 1 := by rw [hγh]; linarith
  have hR_2h : 2 * h ≤ R_sm := by
    unfold h R_sm
    have : 2 * (δ / γ) = (2 * δ) / γ := by ring
    rw [this]; exact div_le_div_of_nonneg_right (by linarith) hγ.le
  have hRsm_div_h : R_sm / h = t_box / (2 * δ) := by unfold R_sm h; field_simp [hγ.ne', hδ_pos.ne']
  have hRJ : R_sm / h ≤ (J : ℝ) := by
    rw [hRsm_div_h]
    have h1 : 1 ≤ t_box / (2 * δ) := (one_le_div (by positivity)).mpr (by linarith)
    have h2 : t_box / δ - 1 < (J : ℝ) := by linarith [Nat.lt_floor_add_one (t_box / δ)]
    have h3 : t_box / (2 * δ) = (t_box / δ) / 2 := by ring
    linarith
  have hB_nn : 0 ≤ B := by unfold B; positivity
  have hB_eq_hd : B = h ^ d / (δ ^ d * Real.sqrt γ) := by
    unfold B h
    rw [div_pow, div_pow, one_pow]
    field_simp [hγ.ne', hδ_pos.ne', (Real.sqrt_pos.mpr hγ).ne']
  have hsqrt_le : Real.sqrt γ ≤ 1 / (B_min_sqrt + 1) := by
    have h1 : γ ≤ 1 / (B_min_sqrt + 1) ^ 2 := hγ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)] at h2
  have hCblk_τs : C_blk * (τ + s) ≤ 2 * ε_main := by
    have h1 : C_blk * τ ≤ ε_main := by
      have ht1 : τ ≤ ε_main / (C_blk + 1) := (min_le_right _ _).trans (min_le_left _ _)
      have ht2 : τ * (C_blk + 1) ≤ ε_main := (le_div_iff₀ (by positivity)).mp ht1
      have ht3 : τ * C_blk ≤ τ * (C_blk + 1) := mul_le_mul_of_nonneg_left (by linarith) hτ_pos.le
      linarith only [ht2, ht3]
    have h2 : C_blk * s ≤ ε_main := by
      have hs1' : s ≤ ε_main / (C_blk + 1) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hs2 : s * (C_blk + 1) ≤ ε_main := (le_div_iff₀ (by positivity)).mp hs1'
      have hs3 : s * C_blk ≤ s * (C_blk + 1) := mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
      linarith only [hs2, hs3]
    linarith only [h1, h2]
  have hpv_close : |pv g.reference β x - pv g.reference α μ| ≤ 2 * ε_main := by
    have h1 : |pv g.reference β x - pv g.reference α x| ≤ ε_main := by
      have hst : |pv g.reference β x - pv g.reference α x| ≤ |β - α| / 2 * Rcp ^ 2 := by
        rw [abs_sub_le_iff]
        refine ⟨had.strength_le x α β, ?_⟩
        rw [abs_sub_comm]; exact had.strength_le x β α
      have hs1' : s ≤ ε_main / (Rcp ^ 2 + 1) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hs2 : s * (Rcp ^ 2 + 1) ≤ ε_main := (le_div_iff₀ (by positivity)).mp hs1'
      have hs3 : s * Rcp ^ 2 ≤ s * (Rcp ^ 2 + 1) := mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
      have hhalf : |β - α| / 2 ≤ s := by linarith only [hβs, abs_nonneg (β - α)]
      have hmul : |β - α| / 2 * Rcp ^ 2 ≤ s * Rcp ^ 2 := mul_le_mul_of_nonneg_right hhalf (sq_nonneg Rcp)
      linarith only [hst, hmul, hs3, hs2]
    have h2 : |pv g.reference α x - pv g.reference α μ| ≤ ε_main := by
      have hshift (a₁ a₂ : ℝ) : pv g.reference α a₁ - pv g.reference α a₂ ≤ |a₁ - a₂| * Rcp := by
        obtain ⟨σ, hM⟩ := had.exists_mx α a₁
        have hle := had.le_pv α a₂ hM.1
        have hσ := had.mem_Icc hM.1
        rw [had.pv_eq hM]
        have hmul : (a₁ - a₂) * σ ≤ |a₁ - a₂| * Rcp :=
          mul_le_mul (le_abs_self _) hσ.2 hσ.1 (abs_nonneg _)
        linarith only [hle, hmul]
      have habs : |pv g.reference α x - pv g.reference α μ| ≤ |x - μ| * Rcp := by
        rw [abs_sub_le_iff]; refine ⟨hshift x μ, ?_⟩
        rw [abs_sub_comm]; exact hshift μ x
      have ht1 : τ ≤ ε_main / (Rcp + 1) := (min_le_right _ _).trans (min_le_right _ _)
      have ht2 : τ * (Rcp + 1) ≤ ε_main := (le_div_iff₀ (by positivity)).mp ht1
      have ht3 : τ * Rcp ≤ τ * (Rcp + 1) := mul_le_mul_of_nonneg_left (by linarith) hτ_pos.le
      have hmul : |x - μ| * Rcp ≤ τ * Rcp := mul_le_mul_of_nonneg_right hxτ hRcp_nn
      linarith only [habs, hmul, ht3, ht2]
    exact (abs_sub_le (pv g.reference β x) (pv g.reference α x) (pv g.reference α μ)).trans (by linarith only [h1, h2])
  have hp_close : |g.p β γ x - pv g.reference α μ| ≤ 3 * ε_main := by
    have hγ1 : γ ≤ γ₁ := hγ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hap := happrox γ hγ hγ1 β hβ_pos (hβs.trans (min_le_left _ _)) x (hxτ.trans (min_le_left _ _))
    exact (abs_sub_le (g.p β γ x) (pv g.reference β x) (pv g.reference α μ)).trans (by linarith only [hap, hpv_close])
  have hε_pair_le : (3 : ℝ) ^ d * phiInterC g / h + 2 * β * M₀ ^ 2 * Glue.oscillation g (γ * h) ≤ ε_main := by
    rw [hγh]
    have h1 : (3 : ℝ) ^ d * phiInterC g / h ≤ ε_main / 2 := by
      have hge : (3 : ℝ) ^ d * phiInterC g / (ε_main / 2) + 1 ≤ h :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hh_ge_min))
      rw [div_le_iff₀ hh0]
      have hmul := (div_le_iff₀ (by positivity : 0 < ε_main / 2)).mp (show (3 : ℝ) ^ d * phiInterC g / (ε_main / 2) ≤ h by linarith only [hge])
      linarith only [hmul]
    have hosc_nn : 0 ≤ Glue.oscillation g δ :=
      sub_nonneg.mpr (integral_mono (step_int g.long hδ_pos (by linarith only [hδ_16]) false)
        (step_int g.long hδ_pos (by linarith only [hδ_16]) true) (step_le g hδ_pos))
    have h2 : 2 * β * M₀ ^ 2 * Glue.oscillation g δ ≤ 2 * (2 * α) * M₀ ^ 2 * Glue.oscillation g δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hβ_hi]) (sq_nonneg M₀)) hosc_nn
    linarith only [h1, h2, hδ_osc]
  have h1h_le : (C_blk + C_cor * (1 + Lc)) / h ≤ ε_main := by
    have hge : (C_blk + C_cor * (1 + Lc)) / ε_main + 1 ≤ h :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hh_ge_min))
    rw [div_le_iff₀ hh0]
    have hmul := (div_le_iff₀ hεmain_pos).mp (show (C_blk + C_cor * (1 + Lc)) / ε_main ≤ h by linarith only [hge])
    linarith only [hmul]
  have hblk_tot : C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h ≤ 3 * ε_main := by
    have heq : C_blk * (τ + s + 1 / h) + C_cor * (1 + Lc) / h =
        C_blk * (τ + s) + (C_blk + C_cor * (1 + Lc)) / h := by ring
    rw [heq]; linarith only [hCblk_τs, h1h_le]
  have hCfish_le : g.K * (32 * (d : ℝ) * ((radiusSet d 1).card : ℝ) ^ 2 * (4 : ℝ) ^ (2 * d) *
      (5 * (R_sm / h)) ^ d * (5 * ((d : ℝ) + 3)) ^ d * (2 * (R_w : ℝ) + 3) ^ d *
      (Kψ / ζ) ^ 2 * Kb ^ 2 * (B ^ 2 / R_sm ^ (d + 2))) / h ^ d ≤ c₃ / 32 := by
    have heq_fac : B ^ 2 / R_sm ^ (d + 2) / h ^ d = γ / ((t_box / 2) ^ (d + 2) * δ ^ d) := by
      unfold B R_sm h
      have h1 : ((1 / γ) ^ d / Real.sqrt γ) ^ 2 = 1 / (γ ^ (2 * d) * γ) := by
        rw [div_pow, div_pow, div_pow, one_pow, one_pow, Real.sq_sqrt hγ.le, ← pow_mul, div_div, mul_comm d 2]
      rw [h1, div_pow, div_pow]
      have hpow : γ ^ (d + 2) * γ ^ d = γ ^ (2 * d) * γ * γ := by
        rw [← pow_add, ← pow_succ, ← pow_succ]; congr 1; omega
      have hden1 : (t_box / 2) ^ (d + 2) ≠ 0 := pow_ne_zero _ (by positivity)
      have hden2 : δ ^ d ≠ 0 := pow_ne_zero _ hδ_pos.ne'
      have hden3 : γ ^ (d + 2) ≠ 0 := pow_ne_zero _ hγ.ne'
      have hden4 : γ ^ d ≠ 0 := pow_ne_zero _ hγ.ne'
      have hden5 : γ ^ (2 * d) * γ ≠ 0 := mul_ne_zero (pow_ne_zero _ hγ.ne') hγ.ne'
      field_simp [hγ.ne', hden1, hden2, hden3, hden4, hden5]
      calc γ ^ (d + 2) * δ ^ d = (γ ^ (d + 2) * γ ^ d) * (δ / γ) ^ d := by
            rw [div_pow]; field_simp [hγ.ne']
        _ = (γ ^ (2 * d) * γ * γ) * (δ / γ) ^ d := by rw [hpow]
        _ = γ ^ (2 * d) * γ ^ 2 * (δ / γ) ^ d := by ring
    have hrew : g.K * (32 * (d : ℝ) * ((radiusSet d 1).card : ℝ) ^ 2 * (4 : ℝ) ^ (2 * d) *
        (5 * (R_sm / h)) ^ d * (5 * ((d : ℝ) + 3)) ^ d * (2 * (R_w : ℝ) + 3) ^ d *
        (Kψ / ζ) ^ 2 * Kb ^ 2 * (B ^ 2 / R_sm ^ (d + 2))) / h ^ d = C_fish_lin * γ := by
      rw [hRsm_div_h, mul_div_assoc, mul_div_assoc, heq_fac]
      unfold C_fish_lin; ring
    rw [hrew]
    have hγ_f : γ ≤ (c₃ / 32) / (C_fish_lin + 1) := hγ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hf1 : γ * (C_fish_lin + 1) ≤ c₃ / 32 := (le_div_iff₀ (by positivity)).mp hγ_f
    have hf2 : γ * C_fish_lin ≤ γ * (C_fish_lin + 1) := mul_le_mul_of_nonneg_left (by linarith) hγ.le
    linarith only [hf1, hf2]
  have hT_ent_le : g.T * (κ * h ^ d + 1 + (3 : ℝ) ^ d * Real.log 2) / h ^ d + g.T / h ^ d ≤ c₃ / 8 := by
    have hge : (g.T * (1 + (3 : ℝ) ^ d * Real.log 2) + g.T) / (c₃ / 32) + 1 ≤ h :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hh_ge_min)))
    have h1 : (g.T * (1 + (3 : ℝ) ^ d * Real.log 2) + g.T) / h ^ d ≤ c₃ / 32 := by
      rw [div_le_iff₀ hhd_pos]
      have h2 := (div_le_iff₀ (by positivity : 0 < c₃ / 32)).mp
        (show (g.T * (1 + (3 : ℝ) ^ d * Real.log 2) + g.T) / (c₃ / 32) ≤ h by linarith only [hge])
      have h3 := mul_le_mul_of_nonneg_left hhd_ge_h (show 0 ≤ c₃ / 32 by positivity)
      linarith only [h2, h3]
    have hκ_T : g.T * κ ≤ c₃ / 16 := by
      unfold κ
      have h1' : g.T ≤ 1 + g.T := by linarith
      have hT1 : 0 < 1 + g.T := by linarith [g.temp_nonneg]
      calc g.T * (c₃ / (16 * (1 + g.T))) ≤ (1 + g.T) * (c₃ / (16 * (1 + g.T))) :=
            mul_le_mul_of_nonneg_right h1' (by positivity)
        _ = c₃ / 16 := by field_simp [hT1.ne']
    have hsp : g.T * (κ * h ^ d + 1 + (3 : ℝ) ^ d * Real.log 2) / h ^ d + g.T / h ^ d =
        g.T * κ + (g.T * (1 + (3 : ℝ) ^ d * Real.log 2) + g.T) / h ^ d := by
      field_simp [hhd_pos.ne']; ring
    rw [hsp]; linarith only [hκ_T, h1, hc3]
  have hκhd_big : 4 * ((d : ℝ) * Real.log 9 + Real.log 8) + 2 * ((d : ℝ) + (d : ℝ) * Real.log 5 + 2) +
      2 * (Real.log (2 * (5 : ℝ) ^ d * (Cap ^ 2 + 1) / (ε₂_targ / 3) + 1) + (d : ℝ)) ≤ κ * h ^ d := by
    have hge : (4 * ((d : ℝ) * Real.log 9 + Real.log 8) + 2 * ((d : ℝ) + (d : ℝ) * Real.log 5 + 2) +
        2 * (Real.log (2 * (5 : ℝ) ^ d * (Cap ^ 2 + 1) / (ε₂_targ / 3) + 1) + (d : ℝ))) / κ + 1 ≤ h :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hh_ge_min)))
    have h1 := (div_le_iff₀ hκ_pos).mp (show _ / κ ≤ h by linarith only [hge])
    have h2 := mul_le_mul_of_nonneg_left hhd_ge_h hκ_pos.le
    linarith only [h1, h2]
  have hpos1 : 0 ≤ 4 * ((d : ℝ) * Real.log 9 + Real.log 8) :=
    mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
      (Real.log_nonneg (by norm_num)))
  have hpos2 : 0 ≤ 2 * ((d : ℝ) + (d : ℝ) * Real.log 5 + 2) :=
    mul_nonneg (by norm_num) (add_nonneg (add_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))) (by norm_num))
  have hpos3 : 0 ≤ 2 * (Real.log (2 * (5 : ℝ) ^ d * (Cap ^ 2 + 1) / (ε₂_targ / 3) + 1) + (d : ℝ)) :=
    mul_nonneg (by norm_num) (add_nonneg (Real.log_nonneg (by
      have hnn : 0 ≤ 2 * (5 : ℝ) ^ d * (Cap ^ 2 + 1) / (ε₂_targ / 3) := by positivity
      linarith only [hnn])) (Nat.cast_nonneg _))
  have hB_tail : A_f_log + κ * h ^ d / 2 ≤ η * B / 4 := by
    rw [hB_eq_hd]
    have h1 : B_min_sqrt + 1 ≤ 1 / Real.sqrt γ := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hγ)]
      have hsq := (le_div_iff₀ (by positivity : 0 < B_min_sqrt + 1)).mp hsqrt_le; linarith only [hsq]
    have h2 : 4 * δ ^ d * (|A_f_log| + κ + 1) / η ≤ 1 / Real.sqrt γ := (le_max_left _ _).trans (by linarith only [h1])
    have h3 : (|A_f_log| + κ + 1) ≤ η / (4 * δ ^ d * Real.sqrt γ) := by
      have h4 := (div_le_iff₀ hη_pos).mp h2
      rw [le_div_iff₀ (by positivity)]
      have h5 := mul_le_mul_of_nonneg_left h4 (Real.sqrt_pos.mpr hγ).le
      have hcancel : Real.sqrt γ * (1 / Real.sqrt γ * η) = η := by field_simp [(Real.sqrt_pos.mpr hγ).ne']
      linarith only [h5, hcancel]
    have h4 : η * (h ^ d / (δ ^ d * Real.sqrt γ)) / 4 = h ^ d * (η / (4 * δ ^ d * Real.sqrt γ)) := by ring
    rw [h4]
    have hhd1 : 1 ≤ h ^ d := one_le_pow₀ hh1
    have hmul := mul_le_mul_of_nonneg_left h3 hhd_pos.le
    have hA_le : A_f_log ≤ |A_f_log| * h ^ d := (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hhd1)
    have hκ_le : κ * h ^ d / 2 ≤ κ * h ^ d := by linarith only [mul_nonneg hκ_pos.le hhd_pos.le]
    have h1_le : (0 : ℝ) ≤ h ^ d := hhd_pos.le
    linarith only [hmul, hA_le, hκ_le, h1_le]
  have hB_glob : Cap ^ 2 * Real.exp (-B / 2) ≤ ε₂_targ / 3 := by
    rw [hB_eq_hd]
    have h1 : 2 * δ ^ d * (Real.log ((Cap ^ 2 + 1) / (ε₂_targ / 3) + 1) + 1) ≤ 1 / Real.sqrt γ := by
      have hsq : B_min_sqrt + 1 ≤ 1 / Real.sqrt γ := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hγ)]
        have hs' := (le_div_iff₀ (by positivity : 0 < B_min_sqrt + 1)).mp hsqrt_le; linarith only [hs']
      exact (le_max_right _ _).trans (by linarith only [hsq])
    have h2 : Real.log ((Cap ^ 2 + 1) / (ε₂_targ / 3) + 1) ≤ h ^ d / (δ ^ d * Real.sqrt γ) / 2 := by
      have h3 : Real.log ((Cap ^ 2 + 1) / (ε₂_targ / 3) + 1) + 1 ≤ 1 / (2 * δ ^ d * Real.sqrt γ) := by
        rw [le_div_iff₀ (by positivity)]
        have h3' := mul_le_mul_of_nonneg_right h1 (Real.sqrt_pos.mpr hγ).le
        have hc : 1 / Real.sqrt γ * Real.sqrt γ = 1 := by field_simp [(Real.sqrt_pos.mpr hγ).ne']
        linarith only [h3', hc]
      have h4 : 1 / (2 * δ ^ d * Real.sqrt γ) ≤ h ^ d / (δ ^ d * Real.sqrt γ) / 2 := by
        have hhd1 : 1 ≤ h ^ d := one_le_pow₀ hh1
        have heq : h ^ d / (δ ^ d * Real.sqrt γ) / 2 = h ^ d * (1 / (2 * δ ^ d * Real.sqrt γ)) := by ring
        rw [heq]; exact le_mul_of_one_le_left (by positivity) hhd1
      linarith only [h3, h4]
    have hexp : Real.exp (-(h ^ d / (δ ^ d * Real.sqrt γ)) / 2) ≤ 1 / ((Cap ^ 2 + 1) / (ε₂_targ / 3) + 1) := by
      have hneg : -(h ^ d / (δ ^ d * Real.sqrt γ)) / 2 ≤ -Real.log ((Cap ^ 2 + 1) / (ε₂_targ / 3) + 1) := by linarith only [h2]
      exact (Real.exp_le_exp.mpr hneg).trans (by rw [Real.exp_neg, Real.exp_log (by positivity), one_div])
    have hmul := mul_le_mul_of_nonneg_left hexp (sq_nonneg Cap)
    refine hmul.trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have hrew : (ε₂_targ / 3) * ((Cap ^ 2 + 1) / (ε₂_targ / 3) + 1) = Cap ^ 2 + 1 + ε₂_targ / 3 := by
      field_simp [hε₂_targ.ne']
    linarith only [hrew, hε₂_targ]
  have hhid_bound : Cap ^ 2 * (2 * (5 : ℝ) ^ d * Real.exp ((d : ℝ) - κ * h ^ d / 2)) ≤ ε₂_targ / 3 := by
    have hlog_le : Real.log (2 * (5 : ℝ) ^ d * (Cap ^ 2 + 1) / (ε₂_targ / 3) + 1) + (d : ℝ) ≤ κ * h ^ d / 2 := by
      linarith only [hκhd_big, hpos1, hpos2]
    have hexp : Real.exp ((d : ℝ) - κ * h ^ d / 2) ≤ 1 / (2 * (5 : ℝ) ^ d * (Cap ^ 2 + 1) / (ε₂_targ / 3) + 1) := by
      have hneg : (d : ℝ) - κ * h ^ d / 2 ≤ -Real.log (2 * (5 : ℝ) ^ d * (Cap ^ 2 + 1) / (ε₂_targ / 3) + 1) := by linarith only [hlog_le]
      exact (Real.exp_le_exp.mpr hneg).trans (by rw [Real.exp_neg, Real.exp_log (by positivity), one_div])
    have hmul := mul_le_mul_of_nonneg_left hexp (show 0 ≤ Cap ^ 2 * (2 * (5 : ℝ) ^ d) by positivity)
    rw [← mul_assoc]
    refine hmul.trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have hrew : (ε₂_targ / 3) * (2 * (5 : ℝ) ^ d * (Cap ^ 2 + 1) / (ε₂_targ / 3) + 1) =
        2 * (5 : ℝ) ^ d * (Cap ^ 2 + 1) + ε₂_targ / 3 := by field_simp [hε₂_targ.ne']
    have h5p : (0 : ℝ) < (5 : ℝ) ^ d := pow_pos (by norm_num) d
    have hcap1 : Cap ^ 2 * (2 * (5 : ℝ) ^ d) ≤ 2 * (5 : ℝ) ^ d * (Cap ^ 2 + 1) := by
      have : (0 : ℝ) ≤ 2 * (5 : ℝ) ^ d := by positivity
      linarith only [this]
    linarith only [hrew, hcap1, hε₂_targ]
  have hsm_cl : ((radiusSet d 1).card : ℝ) * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d * (h / R_sm) ≤ ζ := by
    have hhr : h / R_sm = 2 * δ / t_box := by unfold h R_sm; field_simp [hγ.ne', ht_pos.ne']
    rw [hhr]; exact hsm_close_δ
  have hsm_lip_h : 2 * ((radiusSet d 1).card : ℝ) * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d *
      ((2 + (s_lip : ℝ)) * h / R_sm) ≤ ζ / 8 := by
    have heq : (2 + (s_lip : ℝ)) * h / R_sm = (2 + (s_lip : ℝ)) * (2 * δ / t_box) := by
      unfold h R_sm; field_simp [hγ.ne', ht_pos.ne']
    rw [heq]; simpa only [C_sm, mul_assoc] using hsm_lip_δ
  have hh_cor_W : 2 * C_cor * (2 * (3 : ℝ) ^ d) / (c₃ / 16) + 1 ≤ h :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hh_ge_min)))
  have hh_cor_ν : 2 * C_cor / ((c₃ / 16) * c_iso) + 1 ≤ h :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hh_ge_min)))
  exact gap_at_fixed_gamma g hd lim hψ hKψ hKb hα hβ_lo hβ_hi hβ_pos hγ hh_r5 hγh1 hγh hR_2h hlr rfl hε
    hm_mem.1 hm_mem.2 hderiv hc hc3 hbcn hCcor_pos hcmid hcmid_eq hCap hCap_eq hC2 hC2_eq hbdeep rfl
    hB_nn hη_pos hη_le1 hκ_pos hxτ hβs hεmain_pos hε₂_targ hAglu_pos rfl rfl
    (by unfold A_glu c_θ; linarith) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _))
    (by have h9 : ε_main ≤ ε_W_targ / 9 := (min_le_right _ _).trans (min_le_left _ _); linarith only [h9])
    (min_le_left _ _) (min_le_right _ _) hM hD0_1 (by rw [hγh]; exact hR_range_D0) hRJ hs1 hsJ_D0
    hδ_le rfl hsm_cl hsm_lip_h hratio_δ hη_split hη_deep hp_close hε_pair_le hblk_tot hCfish_le hT_ent_le
    (by linarith only [hκhd_big, hpos2, hpos3]) (by linarith only [hκhd_big, hpos1, hpos3]) hB_tail hB_glob hhid_bound hh_cor_W hh_cor_ν
    ((hpatch_all β hβ_lo δ hδ_pos hδ_le).2.2.2 γ h hγ hh0 hγh)
    (fun u Q hD hQ sys z hz b => hsb_all u Q hD hQ sys hh_r5 hCcor_pos.le hxτ hβs z hz b)
    (fun ν' _ hν' n' u Z _ _ Q D hD hQ hsum hsym => hsys_M β x hβ_pos hβ_Mbnd hx_Mbnd γ h hγ hh_r5 hγh1 ν' hν' n' u Z Q D hD hQ hsum hsym)
    (fun hν_big hν_charge hNν h2R_lip u hsys =>
      hsplit hψ hKψ hKb hβ_lo hβ_hi hγ hh_r5 hγh1 hγh hR_2h hCcor_pos.le hxτ hβs hB_nn hη_pos
        (mul_pos hκ_pos hhd_pos) hD0_1 (by rw [hγh]; exact hR_range_D0) hRJ hs1 hsJ_D0 hδ_le rfl
        hν_big hν_charge hNν h2R_lip hsm_lip_h hratio_δ u hsys)

end QuantumVDW.TwoPhase

