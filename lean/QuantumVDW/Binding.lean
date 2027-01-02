module

public import QuantumVDW.GapJump

/-! # Vacuum edge and energy per particle -/

@[expose] public section
open MeasureTheory Filter Topology Set

namespace QuantumVDW

/-- A sufficiently small left slope forces pressure zero when positive
pressure implies the dense-phase derivative bound at smooth points. -/
lemma vacuum_at_jump {p : ℝ → ℝ} {z a u v b : ℝ}
    (hp : ConvexOn ℝ univ p) (hn : ∀ x, 0 ≤ p x) (hm : Monotone p)
    (hz : Jump p z u v) (ha : a < z) (hb : u < b)
    (hd : ∀ x ∈ Ioo a z, 0 < p x → ∀ m, HasDerivAt p m x → b ≤ m) :
    ∀ x ≤ z, p x = 0 := by
  have hzero : p z ≤ 0 := by
    by_contra! hpos
    have he : ∀ᶠ x in 𝓝[<] z, 0 < p x :=
      (continuousAt_const.eventually_lt (Pressure.cont hp).continuousAt hpos).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨y, hy, hys⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (he.and (Ioo_mem_nhdsLT ha))
    obtain ⟨t, ht, hdt⟩ := Pressure.smooth_between hp hy
    obtain ⟨htp, hti⟩ := hys ht
    have hle := (hd t hti htp _ hdt).trans (Pressure.rl hp hti.2)
    exact hb.not_ge (hle.trans_eq (hz.left.derivWithin (uniqueDiffWithinAt_Iio z)))
  exact fun x hx => le_antisymm ((hm hx).trans hzero) (hn x)

/-- If pressure zero is equivalent to the energy lower bound at all particle
numbers, the right slope at the vacuum edge determines an interval of
densities. The edge itself is the limiting energy per particle. -/
theorem energy_limit_at_edge {p : ℝ → ℝ} {E : ℕ → ℝ} {z v : ℝ}
    (sub : Subadditive E) (hc : ConvexOn ℝ univ p)
    (edge : ∀ x, p x = 0 ↔ ∀ n : ℕ, x * n ≤ E n)
    (hp : p z = 0) (hz : z < 0) (hr : HasDerivWithinAt p v (Ioi z) z) (hv : 0 < v) :
    (∀ n : ℕ, z * n ≤ E n) ∧ Tendsto (fun n : ℕ => E n / n) atTop (𝓝 z) := by
  have lo := (edge z).mp hp
  have low : ∀ n : ℕ, z ≤ E n / n := by
    intro n
    by_cases h : n = 0
    · simpa [h] using hz.le
    · exact (le_div_iff₀ (by positivity : 0 < (n : ℝ))).mpr (lo n)
  have hb : BddBelow (range fun n : ℕ => E n / n) := ⟨z, by
    rintro _ ⟨n, rfl⟩
    exact low n⟩
  have hlim := sub.tendsto_lim hb
  have hl : z ≤ sub.lim := ge_of_tendsto hlim (Eventually.of_forall low)
  have hu : sub.lim ≤ z := by
    by_contra! h
    have he : p sub.lim = 0 := by
      apply (edge _).mpr
      intro n
      by_cases h0 : n = 0
      · simpa [h0] using lo 0
      · exact (le_div_iff₀ (by positivity : 0 < (n : ℝ))).mp (sub.lim_le_div hb h0)
    have hs : rightSlope p z ≤ slope p z sub.lim := Pressure.rs hc h
    have heq : rightSlope p z = v := hr.derivWithin (uniqueDiffWithinAt_Ioi z)
    rw [heq, slope_def_field, he, hp, sub_self, zero_div] at hs
    exact hv.not_ge hs
  rw [le_antisymm hu hl] at hlim
  exact ⟨lo, hlim⟩

/-- A constant left branch gives a zero left derivative and the complete affine segment. -/
lemma vacuum_dual {p : ℝ → ℝ} {z v : ℝ} (hc : ConvexOn ℝ univ p)
    (hz : ∀ x ≤ z, p x = 0) (hr : HasDerivWithinAt p v (Ioi z) z) :
    ∀ ρ ∈ Icc 0 v, dual p ρ = ((z * ρ : ℝ) : EReal) := by
  have hl : HasDerivWithinAt p 0 (Iio z) z := by
    apply (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mpr
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field, hz z le_rfl, hz t (le_of_lt ht), sub_self, zero_div]
  intro ρ hρ
  have h1 : leftSlope p z = 0 := hl.derivWithin (uniqueDiffWithinAt_Iio z)
  have h2 : rightSlope p z = v := hr.derivWithin (uniqueDiffWithinAt_Ioi z)
  rw [Pressure.dual_eq hc (h1.le.trans hρ.1) (hρ.2.trans h2.ge), hz z le_rfl, sub_zero]

/-- Proposition 7.13 in a neighborhood of the reference chemical potential. -/
def DensePhase (p : ℝ → ℝ → ℝ) (μ r : ℝ) : Prop :=
  ∀ ε > 0, ∃ τ > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ x : ℝ, |x - μ| ≤ τ → 0 < p γ x → ∀ m, HasDerivAt (p γ) m x → r - ε ≤ m

def FixedJump (p : ℝ → ℝ → ℝ) (μ r : ℝ) : Prop :=
  ∀ ε > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ z u v, |z - μ| ≤ ε ∧ Jump (p γ) z u v ∧ |u - 0| ≤ ε ∧ |v - r| ≤ ε

theorem binding_of_dense {d : ℕ} {g : Gas d} {α μ r : ℝ} (h : SelfBoundData g α μ r)
    (had : Admissible g.reference (closePacking d))
    (jump : FixedJump (g.p α) μ r)
    (hd : DensePhase (g.p α) μ r)
    (hc : ∀ γ > 0, ConvexOn ℝ univ (g.p α γ))
    (hm : ∀ γ > 0, Monotone (g.p α γ)) (hn : ∀ γ > 0, ∀ x, 0 ≤ g.p α γ x)
    (he : ∀ γ > 0, ∀ x, g.p α γ x = 0 ↔ ∀ n : ℕ, x * n ≤ g.E α γ n)
    (hs : ∀ γ > 0, Subadditive (g.E α γ)) :
    ∀ ε > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∃ z : ℝ, |z - μ| ≤ ε ∧ BindingAt (g.p α γ) (g.E α γ) z r ε := by
  intro ε hε
  obtain ⟨-, hr, -, -⟩ := scalarBasic _ _ had _ _ _ _ h.nondegenerate.toKinkWith
  obtain ⟨τ, hτ, γ₁, hγ₁, hD⟩ := hd (r / 4) (by linarith)
  let e := min (min ε (r/4)) (min (τ/2) (-μ/2))
  have hμ := h.negative
  have hepos : 0 < e := lt_min (lt_min hε (by linarith)) (lt_min (by linarith) (by linarith))
  have h1 : e ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : e ≤ r/4 := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : e ≤ τ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : e ≤ -μ/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨γ₂, hγ₂, hj⟩ := jump e hepos
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hγ' => ?_⟩
  obtain ⟨z, u, v, hz, H, hu, hv⟩ := hj γ hγ (le_min_iff.mp hγ').2
  obtain ⟨hzl, hzr⟩ := abs_le.mp hz
  have hz0 : z < 0 := by linarith
  have hv0 : 0 < v := by linarith [(abs_le.mp hv).1]
  have hzero := vacuum_at_jump (hc γ hγ) (hn γ hγ) (hm γ hγ) H
    (a := μ - τ) (b := r-r/4) (by linarith) (by linarith [(abs_le.mp hu).2])
    (fun x hx => hD γ hγ (le_min_iff.mp hγ').1 x (abs_le.mpr
      ⟨by linarith [hx.1], by linarith [hx.2]⟩))
  obtain ⟨hlo, hlim⟩ := energy_limit_at_edge (hs γ hγ) (hc γ hγ) (he γ hγ)
    (hzero z le_rfl) hz0 H.right hv0
  refine ⟨z, hz.trans h1, hz0, hzero, ⟨v, H.right, hv.trans h1⟩, ?_, hlo, hlim⟩
  exact fun ρ hρ => vacuum_dual (hc γ hγ) hzero H.right ρ
    ⟨hρ.1, by linarith [hρ.2, (abs_le.mp hv).1]⟩

end QuantumVDW
