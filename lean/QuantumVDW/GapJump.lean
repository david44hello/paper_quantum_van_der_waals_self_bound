module

public import QuantumVDW.ConvexPressure

/-! # A forbidden interval of derivatives forces a jump -/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section

namespace QuantumVDW.Pressure

variable {p : ℝ → ℝ} {a b μ x y : ℝ}

/-- The left slope is a limit of slopes at differentiability points strictly to the left. -/
lemma left_bound (hp : ConvexOn ℝ univ p) (ha : a < μ)
    (h : ∀ t ∈ Ioo a μ, HasDerivAt p (rightSlope p t) t → rightSlope p t ≤ x) :
    leftSlope p μ ≤ x := by
  refine le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp (left hp μ)) ?_
  filter_upwards [Ioo_mem_nhdsLT ha] with t ht
  rw [slope_comm]
  by_contra! hc
  have he : ∀ᶠ z in 𝓝[<] μ, x < slope p t z :=
    (continuousAt_const.eventually_lt (slope_cont hp ht.2.ne) hc).filter_mono nhdsWithin_le_nhds
  obtain ⟨u, hu, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (he.and (Ioo_mem_nhdsLT ht.2))
  obtain ⟨z, hz, hd⟩ := smooth_between hp hu
  obtain ⟨hlt, htz, hzm⟩ := hs hz
  exact hlt.not_ge ((sl hp htz).trans ((lr hp z).trans (h z ⟨ht.1.trans htz, hzm⟩ hd)))

/-- The corresponding bound on the right, without assuming differentiability at μ. -/
lemma right_bound (hp : ConvexOn ℝ univ p) (hb : μ < b)
    (h : ∀ t ∈ Ioo μ b, HasDerivAt p (rightSlope p t) t → y ≤ rightSlope p t) :
    y ≤ rightSlope p μ := by
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp (right hp μ)) ?_
  filter_upwards [Ioo_mem_nhdsGT hb] with t ht
  rw [slope_comm]
  by_contra! hc
  have he : ∀ᶠ z in 𝓝[>] μ, slope p t z < y :=
    ((slope_cont hp ht.1.ne').eventually_lt continuousAt_const hc).filter_mono nhdsWithin_le_nhds
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (he.and (Ioo_mem_nhdsGT ht.1))
  obtain ⟨z, hz, hd⟩ := smooth_between hp hu
  obtain ⟨hlt, hmz, hzt⟩ := hs hz
  rw [slope_comm] at hlt
  exact hlt.not_ge ((h z ⟨hmz, hzt.trans ht.2⟩ hd).trans (rs hp hzt))

/-- A derivative gap is required only at points of differentiability. -/
theorem gap_jump (hp : ConvexOn ℝ univ p) (hab : a ≤ b) (hxy : x < y)
    (ha : leftSlope p a ≤ x) (hb : y ≤ rightSlope p b)
    (gap : ∀ t ∈ Ioo a b, ∀ z, HasDerivAt p z t → z ∉ Icc x y) :
    ∃ z ∈ Icc a b, leftSlope p z ≤ x ∧ y ≤ rightSlope p z ∧
      Jump p z (leftSlope p z) (rightSlope p z) := by
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
    (f := fun t => p t - (x + y) / 2 * t) (((cont hp).sub (continuous_const.mul continuous_id)).continuousOn)
  have hm : ∀ t ∈ Icc a b, p z - (x + y) / 2 * z ≤ p t - (x + y) / 2 * t :=
    fun t ht => hmin ht
  have hl : leftSlope p z ≤ x := by
    rcases hz.1.eq_or_lt with he | he
    · rwa [← he]
    have hmid := deriv_left_le (left hp z) he fun t ht => hm t ⟨ht.1, ht.2.trans hz.2⟩
    apply left_bound hp he
    intro t ht hd
    have hu := (rl hp ht.2).trans hmid
    by_contra! h
    exact gap t ⟨ht.1, ht.2.trans_le hz.2⟩ _ hd ⟨h.le, by linarith⟩
  have hr : y ≤ rightSlope p z := by
    rcases hz.2.eq_or_lt with he | he
    · rwa [he]
    have hmid := deriv_right_ge (right hp z) he fun t ht => hm t ⟨hz.1.trans ht.1, ht.2⟩
    apply right_bound hp he
    intro t ht hd
    have hu := hmid.trans (monoR hp ht.1.le)
    by_contra! h
    exact gap t ⟨hz.1.trans_lt ht.1, ht.2⟩ _ hd ⟨by linarith, h.le⟩
  exact ⟨z, hz, hl, hr, jump hp (hl.trans_lt (hxy.trans_le hr))⟩

end QuantumVDW.Pressure

namespace QuantumVDW

/-- Legendre duality turns a pressure jump into the affine interval in Theorem 1.1. -/
theorem densityJump_of_local {d : ℕ} (g : Gas d)
    (conv : ∀ α > 0, ∀ γ > 0, ConvexOn ℝ univ (g.p α γ))
    (hj : LocalJump g.reference g.p) : DensityJump g := by
  intro α hα μ l r hnd ε hε
  obtain ⟨s, hs, γ₀, hγ₀, h⟩ := hj α hα μ l r hnd ε hε
  refine ⟨γ₀, hγ₀, fun γ hγ hγ' => ?_⟩
  obtain ⟨z, u, v, hz, hjump, hu, hv⟩ := h γ hγ hγ' α (by simpa using hs.le)
  refine ⟨z, u, v, hz, hjump, hu, hv, -g.p α γ z, z, fun ρ hρ => ?_⟩
  have hL : leftSlope (g.p α γ) z = u := hjump.left.derivWithin (uniqueDiffWithinAt_Iio z)
  have hR : rightSlope (g.p α γ) z = v := hjump.right.derivWithin (uniqueDiffWithinAt_Ioi z)
  rw [Pressure.dual_eq (x := z) (conv α hα γ hγ)
    (by linarith [hρ.1, (abs_le.mp hu).2] : leftSlope (g.p α γ) z ≤ ρ)
    (by linarith [hρ.2, (abs_le.mp hv).1] : ρ ≤ rightSlope (g.p α γ) z)]
  congr 1
  ring

end QuantumVDW
