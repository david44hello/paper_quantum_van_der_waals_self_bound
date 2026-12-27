module

public import QuantumVDW.Comparison
public import QuantumVDW.Concentration
public import QuantumVDW.Transition
public import QuantumVDW.Binding

/-! # The finite-volume contradiction in Proposition 6.1 -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace QuantumVDW

/-- The distribution of a finite list of observables in growing boxes.
Only the density is recorded here. Extra observables of the same finite
outcomes will specify the measured phase fractions. -/
structure DensityLaw (p : ℝ → ℝ) (T μ : ℝ) where
  Ω : ℕ → Type
  [finite : ∀ i, Fintype (Ω i)]
  law : ∀ i, Law (Ω i)
  X : ∀ i, Ω i → ℝ
  volume : ℕ → ℝ
  pressure : ℕ → ℝ → ℝ
  grows : Tendsto volume atTop atTop
  converges : ∀ x, Tendsto (fun i => pressure i x) atTop (𝓝 (p x))
  mgf : 0 < T → ∀ i s, ∑ k, (law i).weight k * Real.exp (s * volume i * X i k / T) =
    Real.exp (volume i * (pressure i (μ + s) - pressure i μ) / T)
  support : T = 0 → ∀ i k, 0 < (law i).weight k →
    ∀ s, pressure i μ + s * X i k ≤ pressure i (μ + s)

attribute [instance] DensityLaw.finite

namespace DensityLaw

variable {p : ℝ → ℝ} {T μ m : ℝ}

theorem concentration (w : DensityLaw p T μ) (hT : 0 ≤ T) (hp : HasDerivAt p m μ) :
    Tendsto (fun i => (w.law i).mean (fun k => |w.X i k - m|)) atTop (𝓝 0) :=
  Concentration.tendsto_sum_mul_abs_sub (Ω := w.Ω) (X := w.X) hT w.grows
    (fun i => (w.law i).nonneg) (fun i => (w.law i).total) hp w.converges w.mgf w.support

theorem mean_limit (w : DensityLaw p T μ) (hT : 0 ≤ T) (hp : HasDerivAt p m μ) :
    Tendsto (fun i => (w.law i).mean (w.X i)) atTop (𝓝 m) :=
  Concentration.tendsto_mean (Ω := w.Ω) (X := w.X)
    (fun i => (w.law i).nonneg) (fun i => (w.law i).total) (w.concentration hT hp)

end DensityLaw

namespace Comparison

/-- A partition of a box into two types and a remainder. The alternative is
the rare-wall case B, or the bounds of Propositions 5.1 and 5.2 in case A.
The letter c denotes the entire cost coefficient per visible block. -/
def TwoPhase {Ω : Type} [Fintype Ω] (w : Law Ω) (X : Ω → ℝ) (l r ε F : ℝ) : Prop :=
  ∃ A B W : Ω → ℝ,
    (∀ i, 0 ≤ A i ∧ 0 ≤ B i ∧ A i + B i ≤ 1) ∧
    (∀ i, 0 ≤ W i) ∧
    (∀ i, W i < 1 → (A i = 1 ∧ B i = 0) ∨ (A i = 0 ∧ B i = 1)) ∧
    r * (1 - w.mean A - w.mean B) ≤ ε / 4 ∧
    w.mean (fun i => |X i - (l*A i + r*B i)|) ≤ ε/8 ∧
    (w.mean W ≤ 1/2 ∨
      ∃ G H c D δ : ℝ, 0 < c ∧ D ≤ c/4 ∧ δ * (r-l) ≤ c * ε / 8 ∧
        G + H + (1-w.mean A-w.mean B) * F + c * w.mean W - D ≤ F ∧
        (0 < w.mean A → w.mean A * F ≤ G + δ / w.mean A * w.mean W) ∧
        (0 < w.mean B → w.mean B * F ≤ H + δ / w.mean B * w.mean W))

theorem gap_of_comparison {p : ℝ → ℝ} {T μ m l r ε : ℝ} (w : DensityLaw p T μ)
    (hT : 0 ≤ T) (hl : 0 ≤ l) (hr : l < r) (hε : 0 < ε)
    (hp : HasDerivAt p m μ)
    (hc : ∀ᶠ i in atTop, TwoPhase (w.law i) (w.X i) l r ε (-w.volume i * w.pressure i μ)) :
    m ∉ Icc (l+ε) (r-ε) := by
  intro hm
  obtain ⟨i, hX, A, B, W, hfrac, hW, hPure, hsmall, hd, alt⟩ :=
    (((w.concentration hT hp).eventually_le_const (by positivity : 0 < ε / 8)).and hc).exists
  have he := density_error hX hd
  have hmany := many_walls hε hm hW hPure he
  rcases alt with hrare | ⟨G, H, c, D, δ, hc, hD, hδ, hs, ha, hb⟩
  · linarith
  · obtain ⟨h1,h2⟩ := both_types hl hm hsmall hfrac he
    have hle := split_glue hε hr h1 h2 ((w.law i).nonnegative hW) hc hD hδ hs ha hb
    linarith

/-- Ground-state analogue. The comparison error vanishes after division
by the volume, and the limiting pressure at μ is strictly positive. -/
theorem dense_of_comparison {p : ℝ → ℝ} {μ m r ε : ℝ} (w : DensityLaw p 0 μ)
    (hp : HasDerivAt p m μ) (hpos : 0 < p μ)
    (θ err : ℕ → ℝ) (herr : Tendsto err atTop (𝓝 0))
    (hbound : ∀ᶠ i in atTop, (1 - θ i) * w.pressure i μ ≤ err i)
    (hθ : ∀ᶠ i in atTop, θ i ≤ 1)
    (hdens : ∀ᶠ i in atTop, θ i * (r - ε) ≤ (w.law i).mean (w.X i)) : r - ε ≤ m := by
  have hlim : Tendsto (fun i => 1 - θ i) atTop (𝓝 0) := by
    have hb := herr.div (w.converges μ) hpos.ne'
    rw [zero_div] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
    · filter_upwards [hθ] with i hi using sub_nonneg.mpr hi
    · filter_upwards [hbound, (w.converges μ).eventually_const_lt hpos] with i hi hi'
      exact (le_div_iff₀ hi').mpr hi
  have ht : Tendsto θ atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  have hx := le_of_tendsto_of_tendsto (ht.mul_const (r-ε)) (w.mean_limit le_rfl hp) hdens
  simpa using hx

end Comparison
end QuantumVDW
