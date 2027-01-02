module

public import QuantumVDW.Endpoints

/-! # Test of `endpoint_slopes`: the function `0` on `[0, 1]` with strength `1`

The pressure is `max 0 (x + 1/2)`, with a nondegenerate kink at `-1/2` and densities `0` and `1`.
So the hypotheses of the theorem can be satisfied.
-/

@[expose] public section
open Set

namespace QuantumVDW.Endpoints.Example

open Classical in
/-- `0` on `[0, 1]` and `⊤` elsewhere. -/
noncomputable def box (ρ : ℝ) : EReal := if ρ ∈ Icc (0 : ℝ) 1 then 0 else ⊤

lemma box_in {ρ : ℝ} (h : ρ ∈ Icc (0 : ℝ) 1) : box ρ = 0 := ite_eq_left h

lemma box_out {ρ : ℝ} (h : ρ ∉ Icc (0 : ℝ) 1) : box ρ = ⊤ := ite_eq_right h

lemma box_lt {ρ : ℝ} : box ρ < ⊤ ↔ ρ ∈ Icc (0 : ℝ) 1 := by
  by_cases h : ρ ∈ Icc (0 : ℝ) 1
  · simp [box_in h, h]
  · simp [box_out h, h]

lemma box_nonneg (ρ : ℝ) : 0 ≤ box ρ := by
  by_cases h : ρ ∈ Icc (0 : ℝ) 1
  · rw [box_in h]
  · rw [box_out h]; exact le_top

lemma box_convex : ConvexFn box := by
  intro x y s t hs ht hst
  have hs' : (0 : EReal) ≤ (s : EReal) := by exact_mod_cast hs
  have ht' : (0 : EReal) ≤ (t : EReal) := by exact_mod_cast ht
  have n1 : 0 ≤ (s : EReal) * box x := mul_nonneg hs' (box_nonneg x)
  have n2 : 0 ≤ (t : EReal) * box y := mul_nonneg ht' (box_nonneg y)
  rcases hs.eq_or_lt with rfl | hs0
  · obtain rfl : t = 1 := by linarith
    simp
  rcases ht.eq_or_lt with rfl | ht0
  · obtain rfl : s = 1 := by linarith
    simp
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · by_cases hy : y ∈ Icc (0 : ℝ) 1
    · have hxy : s * x + t * y ∈ Icc (0 : ℝ) 1 := convex_Icc (0 : ℝ) 1 hx hy hs ht hst
      rw [box_in hxy]
      exact add_nonneg n1 n2
    · rw [box_out hy, EReal.coe_mul_top_of_pos ht0,
        EReal.add_top_of_ne_bot (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero n1))]
      exact le_top
  · rw [box_out hx, EReal.coe_mul_top_of_pos hs0,
      EReal.top_add_of_ne_bot (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero n2))]
    exact le_top

lemma box_lsc : LowerSemicontinuous box := by
  intro x y hy
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · rw [box_in hx] at hy
    exact Filter.Eventually.of_forall fun z => hy.trans_le (box_nonneg z)
  · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with z hz
    rw [box_out hz]
    rwa [box_out hx] at hy

lemma box_admissible : Admissible box 1 where
  pos := one_pos
  zero := box_in (by simp)
  ne_bot ρ := (lt_of_lt_of_le EReal.bot_lt_zero (box_nonneg ρ)).ne'
  convex := box_convex
  lsc := box_lsc
  top_left ρ h := box_out fun h' => absurd h'.1 (not_le.2 h)
  top_right ρ h := box_out fun h' => absurd h'.2 (not_le.2 h)
  finite ρ h0 h1 := box_lt.2 ⟨h0, h1.le⟩

lemma box_mx {ρ : ℝ} (h : ρ = 0 ∨ ρ = 1) : Mx box 1 (-1 / 2) ρ := by
  have hρ : ρ ∈ Icc (0 : ℝ) 1 := by rcases h with rfl | rfl <;> simp
  refine ⟨box_lt.2 hρ, fun σ hσ => ?_⟩
  have hσ' := box_lt.1 hσ
  rw [box_in hρ, box_in hσ']
  rcases h with rfl | rfl <;> nlinarith [mul_nonneg hσ'.1 (sub_nonneg.2 hσ'.2)]

lemma box_pv : pv box 1 (-1 / 2) = 0 := by
  rw [box_admissible.pv_eq (box_mx (Or.inl rfl)), box_in (by simp)]
  simp

lemma box_quad (ρ : ℝ) :
    ((1 / 2 * min (|ρ - 0| ^ 2) (|ρ - 1| ^ 2) : ℝ) : EReal) ≤ Wv box 1 (-1 / 2) ρ := by
  by_cases h : ρ ∈ Icc (0 : ℝ) 1
  · rw [box_admissible.Wv_coe 1 (-1 / 2) (box_lt.2 h), EReal.coe_le_coe_iff, box_pv, box_in h,
      sq_abs, sq_abs]
    have h2 : min ((ρ - 0) ^ 2) ((ρ - 1) ^ 2) ≤ ρ * (1 - ρ) := by
      rcases le_total ρ (1 / 2) with h3 | h3
      · refine (min_le_left _ _).trans ?_
        nlinarith [mul_nonneg h.1 (sub_nonneg.2 h3)]
      · refine (min_le_right _ _).trans ?_
        nlinarith [mul_nonneg (sub_nonneg.2 h.2) (sub_nonneg.2 h3)]
    simp only [EReal.toReal_zero]
    linarith
  · rw [Admissible.Wv_top (fun h' => h (box_lt.1 h'))]
    exact le_top

lemma box_kink : NondegKink box 1 (-1 / 2) 0 1 := by
  have h0 := box_mx (Or.inl rfl)
  have h1 := box_mx (Or.inr rfl)
  exact ⟨box_admissible.kinkWith_iff.2 ⟨⟨⟨h0, fun ρ h => (box_admissible.mem_Icc h.1).1⟩,
    ⟨h1, fun ρ h => (box_admissible.mem_Icc h.1).2⟩⟩, one_pos⟩, 1 / 2, by norm_num, box_quad⟩

/-- The theorem for this function, with the pressure itself in place of `p`. -/
example : ∃ t > 0, -(1 / 4) ≤ leftSlope (pv box 1) (-1 / 2 - t) ∧
    rightSlope (pv box 1) (-1 / 2 - t) ≤ 1 / 4 ∧ 3 / 4 ≤ leftSlope (pv box 1) (-1 / 2 + t) ∧
    rightSlope (pv box 1) (-1 / 2 + t) ≤ 5 / 4 := by
  obtain ⟨t, ht, H⟩ := endpoint_slopes box_admissible box_kink (1 / 4) (by norm_num)
  obtain ⟨s, hs, δ, hδ, H'⟩ := H t ht le_rfl
  obtain ⟨h1, h2, h3, h4⟩ := H' 1 (by simpa using hs.le) (pv box 1)
    (convexOn_pv box_admissible 1) fun x _ => by simpa using hδ.le
  exact ⟨t, ht, by linarith, by linarith, by linarith, by linarith⟩

/-- The quadratic estimate for this function on the right side. -/
example {u : ℝ} (hu : 0 ≤ u) :
    u ≤ pv box 1 (-1 / 2 + u) ∧ pv box 1 (-1 / 2 + u) ≤ u + u ^ 2 / 2 := by
  obtain ⟨h1, h2⟩ := pv_right box_admissible box_kink.toKinkWith (by norm_num) box_quad hu
  rw [box_pv] at h1 h2
  constructor <;> linarith

end QuantumVDW.Endpoints.Example
