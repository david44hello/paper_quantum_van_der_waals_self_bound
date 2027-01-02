module

public import Mathlib

/-!
# Choosing a scale by the mean visible area
## version 0.10 — 20261226. A slow decrease pays for pivotal sites at the preceding scale. Rapid decreases at all earlier scales bound the total hidden volume by a geometric sum.
-/

@[expose] public section
open Filter Topology
noncomputable section
namespace QuantumVDW.Walls

variable {Y : ℕ → ℝ} {B C ε q τ : ℝ} {j : ℕ}

lemma stopped (hn : ∀ i, 0 ≤ Y i) (hq : 0 < q) (h1 : q < 1) (ht : 0 < τ) :
    ∃ j, q * Y j ≤ Y (j+1) + τ ∧ ∀ i < j, Y (i+1) ≤ q * Y i := by
  classical
  have hex : ∃ j, q * Y j ≤ Y (j+1) + τ := by
    by_contra! h
    have he (i : ℕ) : Y i ≤ q^i * Y 0 := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ',mul_assoc]
        exact le_trans (by linarith [h i]) (mul_le_mul_of_nonneg_left ih hq.le)
    have hl : Tendsto (fun i : ℕ => q * (q^i * Y 0)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le h1).mul_const (Y 0)).const_mul q
    obtain ⟨i,hi⟩ := (hl.eventually (gt_mem_nhds ht)).exists
    change q * (q^i * Y 0) < τ at hi
    linarith [mul_le_mul_of_nonneg_left (he i) hq.le,hn (i+1),h i]
  refine ⟨Nat.find hex,Nat.find_spec hex,?_⟩
  intro i hi
  have he : ¬ q * Y i ≤ Y (i+1) + τ := Nat.find_min hex hi
  linarith

lemma weighted_tail (hn : ∀ i, 0 ≤ Y i) (hb : 0 ≤ B) (hq : 0 < q) (hq' : B*q ≤ 1/2)
    (hs : ∀ i < j, Y (i+1) ≤ q * Y i) :
    (∑ i ∈ Finset.range j, B^(i+1) * Y (i+1)) ≤ 2*B*q*Y 0 := by
  let f := fun i => B^i * Y i
  have hstep (i : ℕ) (hi : i < j) : f (i+1) ≤ B*q * f i := by
    unfold f
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left (hs i hi) (by positivity : 0 ≤ B^i * B)]
  have haux : ∀ k ≤ j, (∑ i ∈ Finset.range k, f (i+1)) + 2*B*q*f k ≤ 2*B*q*Y 0 := by
    intro k
    induction k with
    | zero => intro _; simp [f]
    | succ k ih =>
      intro hk
      have hn' : 0 ≤ f (k+1) := mul_nonneg (by positivity) (hn _)
      rw [Finset.sum_range_succ]
      linarith [ih (by omega),hstep k hk,mul_le_mul_of_nonneg_right hq' hn']
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
    (mul_nonneg (pow_nonneg hb j) (hn j)))) (haux j le_rfl)

theorem choose_ratio (hb : 1 ≤ B) (hc : 0 < C) (he : 0 < ε) :
    ∃ q > 0, ∀ Y : ℕ → ℝ, (∀ i, 0 ≤ Y i) → ∀ τ > 0,
      ∃ j, q * Y j ≤ Y (j+1) + τ ∧
        C * (∑ i ∈ Finset.range j, B^(i+1) * Y (i+1)) ≤ ε * Y 0 := by
  have hB := zero_lt_one.trans_le hb
  let q := min (1/(2*B)) (ε/(2*B*C))
  have hq : 0 < q := lt_min (by positivity) (by positivity)
  have hq1 := (le_div_iff₀ (by positivity : 0 < 2*B)).mp
    (show q ≤ 1/(2*B) from min_le_left _ _)
  have hq2 := (le_div_iff₀ (by positivity : 0 < 2*B*C)).mp
    (show q ≤ ε/(2*B*C) from min_le_right _ _)
  refine ⟨q,hq,?_⟩
  intro Y hn τ ht
  have hlt : q < 1 := by nlinarith
  obtain ⟨j,hj,hs⟩ := stopped hn hq hlt ht
  refine ⟨j,hj,?_⟩
  have hh := weighted_tail hn hB.le hq (by linarith) hs
  linarith [mul_le_mul_of_nonneg_left hh hc.le,mul_le_mul_of_nonneg_right hq2 (hn 0)]

end QuantumVDW.Walls
