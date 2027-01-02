module

public import QuantumVDW.Strength

/-! # Recovering a jump from a gap in the derivatives of a convex pressure -/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section

namespace QuantumVDW

def leftSlope (p : ℝ → ℝ) (x : ℝ) := derivWithin p (Iio x) x
def rightSlope (p : ℝ → ℝ) (x : ℝ) := derivWithin p (Ioi x) x

namespace Pressure

variable {p : ℝ → ℝ} {x y : ℝ}

lemma left (hp : ConvexOn ℝ univ p) (x : ℝ) :
    HasDerivWithinAt p (leftSlope p x) (Iio x) x :=
  hp.hasDerivWithinAt_leftDeriv_of_mem_interior (by simp)

lemma right (hp : ConvexOn ℝ univ p) (x : ℝ) :
    HasDerivWithinAt p (rightSlope p x) (Ioi x) x :=
  hp.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)

lemma lr (hp : ConvexOn ℝ univ p) (x : ℝ) : leftSlope p x ≤ rightSlope p x :=
  hp.leftDeriv_le_rightDeriv_of_mem_interior (by simp)

lemma rs (hp : ConvexOn ℝ univ p) (h : x < y) : rightSlope p x ≤ slope p x y :=
  hp.rightDeriv_le_slope_of_mem_interior (by simp) (mem_univ _) h

lemma sl (hp : ConvexOn ℝ univ p) (h : x < y) : slope p x y ≤ leftSlope p y :=
  hp.slope_le_leftDeriv_of_mem_interior (mem_univ _) (by simp) h

lemma rl (hp : ConvexOn ℝ univ p) (h : x < y) : rightSlope p x ≤ leftSlope p y :=
  (rs hp h).trans (sl hp h)

lemma monoR (hp : ConvexOn ℝ univ p) : Monotone (rightSlope p) :=
  fun _ _ h => hp.monotoneOn_rightDeriv (by simp) (by simp) h

lemma monoL (hp : ConvexOn ℝ univ p) : Monotone (leftSlope p) :=
  fun _ _ h => hp.monotoneOn_leftDeriv (by simp) (by simp) h

lemma cont (hp : ConvexOn ℝ univ p) : Continuous p :=
  continuousOn_univ.mp (hp.continuousOn isOpen_univ)

lemma slope_cont (hp : ConvexOn ℝ univ p) (h : x ≠ y) :
    ContinuousAt (slope p x) y := by
  simp only [show slope p x = fun z => (p z - p x) / (z - x) from funext (slope_def_field p x)]
  exact ((cont hp).continuousAt.sub continuousAt_const).div
    (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr h.symm)

/-- At a continuity point of the increasing right derivative the two slopes agree. -/
lemma ae_equal (hp : ConvexOn ℝ univ p) :
    ∀ᵐ x : ℝ, leftSlope p x = rightSlope p x := by
  filter_upwards [(monoR hp).ae_differentiableAt] with x hx
  refine le_antisymm (lr hp x) ?_
  have ht : Tendsto (rightSlope p) (𝓝[<] x) (𝓝 (rightSlope p x)) :=
    hx.continuousAt.continuousWithinAt
  exact le_of_tendsto ht (eventually_mem_nhdsWithin.mono fun _ hy => rl hp hy)

lemma smooth_between (hp : ConvexOn ℝ univ p) (h : x < y) :
    ∃ t ∈ Ioo x y, HasDerivAt p (rightSlope p t) t := by
  have hpos : ∃ᵐ t : ℝ, t ∈ Ioo x y :=
    frequently_ae_iff.mpr ((Measure.measure_Ioo_pos volume).mpr h).ne'
  obtain ⟨t, ht, heq⟩ := (hpos.and_eventually (ae_equal hp)).exists
  have hl := left hp t
  rw [heq] at hl
  exact ⟨t, ht, hasDerivAt_iff_tendsto_slope_left_right.mpr
    ⟨(hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hl,
      (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp (right hp t)⟩⟩

lemma jump (hp : ConvexOn ℝ univ p) (h : leftSlope p x < rightSlope p x) :
    Jump p x (leftSlope p x) (rightSlope p x) := by
  refine ⟨h, fun hd => h.ne ?_, left hp x, right hp x⟩
  exact (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio x)).trans
    (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)).symm

/-- Each density between the slopes supports the pressure at the same point. -/
lemma dual_eq (hp : ConvexOn ℝ univ p) {ρ : ℝ}
    (hl : leftSlope p x ≤ ρ) (hr : ρ ≤ rightSlope p x) :
    dual p ρ = ((x * ρ - p x : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun y => EReal.coe_le_coe_iff.mpr ?_)
    (le_iSup (fun y : ℝ => ((y * ρ - p y : ℝ) : EReal)) x)
  rcases lt_trichotomy y x with h|h|h
  · have he := (sl hp h).trans hl
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at he
    nlinarith
  · rw [h]
  · have he := hr.trans (rs hp h)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at he
    nlinarith

lemma deriv_right_ge {p : ℝ → ℝ} {m z μ b : ℝ} (h : HasDerivWithinAt p m (Ioi μ) μ) (hb : μ < b)
    (hmin : ∀ ν ∈ Icc μ b, p μ - z * μ ≤ p ν - z * ν) : z ≤ m := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 h
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT hb] with ν hν
  have h2 : 0 < ν - μ := sub_pos.2 hν.1
  rw [slope_def_field, le_div_iff₀ h2]
  linarith [hmin ν ⟨hν.1.le, hν.2.le⟩]

lemma deriv_left_le {p : ℝ → ℝ} {m z μ a : ℝ} (h : HasDerivWithinAt p m (Iio μ) μ) (ha : a < μ)
    (hmin : ∀ ν ∈ Icc a μ, p μ - z * μ ≤ p ν - z * ν) : m ≤ z := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 h
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT ha] with ν hν
  have h2 : 0 < μ - ν := sub_pos.2 hν.2
  rw [slope_comm, slope_def_field, div_le_iff₀ h2]
  linarith [hmin ν ⟨hν.1.le, hν.2.le⟩]


end Pressure
end QuantumVDW
