module

public import Mathlib

/-!
# Choosing a cut among nested layers
## version 0.10 — 20261226. Number the layers starting at the deep wall. A polynomial lower bound on the deep price and a uniform upper bound on the total deviation suffice.
-/

@[expose] public section
open Filter Topology
noncomputable section
namespace QuantumVDW.Walls
variable {a b C W : ℝ}

lemma choose_width (d : ℕ) (ha : 0 < a) (hb : 0 < b) (_hc : 0 < C) :
    ∃ m : ℕ, 1 ≤ m ∧ (C + b) * (m:ℝ)^d < (1+a)^m * b := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt d (by linarith : 1 < 1+a)
  have hs := ht.const_mul (C+b)
  rw [mul_zero] at hs
  obtain ⟨m,hm,he⟩ := ((eventually_ge_atTop (1:ℕ)).and (hs.eventually (gt_mem_nhds hb))).exists
  refine ⟨m,hm,?_⟩
  change (C+b) * ((m:ℝ)^d / (1+a)^m) < b at he
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),mul_comm b] at he
  exact he

theorem layer_choice (d : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < C) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ W : ℝ, 0 ≤ W → ∀ v : ℕ → ℝ,
      (∀ i, 0 ≤ v i) → (∑ i ∈ Finset.range m, v i) ≤ C*W →
      ∃ i < m, v i ≤ a * (b / (m:ℝ)^d * W + ∑ j ∈ Finset.range i, v j) := by
  obtain ⟨m,hm,h⟩ := choose_width d ha hb hc
  refine ⟨m,hm,?_⟩
  intro W hw v hv hv'
  have hm' : 0 < m := hm
  have hpow : 1 ≤ (m:ℝ)^d := one_le_pow₀ (by exact_mod_cast hm)
  have h0 : 0 < (m:ℝ)^d := by positivity
  let p := b / (m:ℝ)^d * W
  by_contra! hbad
  have hp : 0 < W := by
    by_contra! hn
    have hz := le_antisymm hn hw
    have he := Finset.single_le_sum (f := v) (fun i _ => hv i)
      (Finset.mem_range.mpr hm')
    have hh := hbad 0 hm'
    rw [hz,mul_zero] at hv'
    simp [hz] at hh
    linarith
  have hf (k : ℕ) (hk : k ≤ m) :
      (1+a)^k * p ≤ p + ∑ i ∈ Finset.range k, v i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc,Finset.sum_range_succ]
      have hi := mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity : 0 ≤ 1+a)
      have hj : a * (p + ∑ i ∈ Finset.range k, v i) < v k := hbad k hk
      linarith
  have hu : p ≤ b*W := mul_le_mul_of_nonneg_right (div_le_self hb.le hpow) hw
  have hl : (C+b)*W < (1+a)^m * p := by
    unfold p
    rw [← mul_assoc,← mul_div_assoc]
    exact mul_lt_mul_of_pos_right ((lt_div_iff₀ h0).mpr h) hp
  linarith [hf m le_rfl]

/-- A single layer works for all components when the estimates are given for the
total mean charges. The width is chosen before any small error tolerance. -/
theorem choose_cut (d : ℕ) {β : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < C)
    (hβ : 0 < β) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ A > 0, ∀ W ≥ 0, ∀ v gain loss : ℕ → ℝ,
      (∀ i, 0 ≤ v i) → (∑ i ∈ Finset.range m, v i) ≤ C*W →
      (∀ i < m, a*(b/(m:ℝ)^d * W + ∑ l ∈ Finset.range i, v l) ≤ gain i) →
      (∀ i < m, loss i ≤ β * v i) →
      ∃ i < m, 2*A*W ≤ gain i - loss i := by
  obtain ⟨m,hm,H⟩ := layer_choice d (show 0 < a/(2*β) by positivity) hb hc
  have hm' : 0 < m := hm
  let A := a * (b/(m:ℝ)^d) / 4
  refine ⟨m,hm,A,by unfold A; positivity,?_⟩
  intro W hW v gain loss hn hv h1 h2
  obtain ⟨i,hi,h⟩ := H W hW v hn hv
  have h3 := mul_le_mul_of_nonneg_left h hβ.le
  rw [← mul_assoc,show β * (a/(2*β)) = a/2 by field_simp] at h3
  have h4 := mul_nonneg ha.le (Finset.sum_nonneg (s := Finset.range i) fun l _ => hn l)
  refine ⟨i,hi,?_⟩
  unfold A
  linarith [h1 i hi,h2 i hi]

end QuantumVDW.Walls
