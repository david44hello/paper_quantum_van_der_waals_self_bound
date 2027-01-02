module

public import QuantumVDW.WrappedKac
public import QuantumVDW.TorusWalls
public import QuantumVDW.LocalizationMixture
public import QuantumVDW.RowOscillation

/-!
# Torus measured state interface (`TorMeasuredSystem`)
## version 0.10 — 20261227.

Defines the explicit energy, particle-count, and measurement expectations on
`Block d ν` together with the `TorMeasuredSystem` bundle consumed by
Propositions 5.1, 5.2, and 6.1 (`TorusSplitMain`, `TorusSplitFinal`,
`TorusGlue`, `TorusGap`).

This file contains no published assumptions: `TorMeasuredSystem` is constructed
unconditionally at `g.T = 0` in `TorusZeroSystem.lean` and for `0 < g.T` in
`TorusThermalSystem.lean` from the Section 2.1 Fock partial-trace primitives in
`Inputs/FockSSA.lean`.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section

namespace QuantumVDW.TwoPhase
open Torus Glue Corridor Kac GridCut Packing _root_.QuantumVDW.Localization

variable {d ν n : ℕ}

open Classical in
/-- Torus boundary of a subset `A ⊆ Block d ν`: blocks in `A` with a torus neighbor outside `A`. -/
def torBoundary [NeZero ν] (A : Finset (Block d ν)) : Finset (Block d ν) :=
  A.filter fun b => ∃ c : Block d ν, TorNb b c ∧ c ∉ A

/-- Lower-envelope torus Kac weight between blocks at torus displacement `k : Block d ν`. -/
def torLowKac (g : Gas d) (β γ h : ℝ) [NeZero ν] (k : Block d ν) : ℝ :=
  ∑ m ∈ radiusSet d 1, linkFactor g β γ h (torLift k + fun a => (ν : ℤ) * m a)

lemma torLowKac_nonneg (g : Gas d) {β γ h : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hh : 0 < h)
    [NeZero ν] (k : Block d ν) : 0 ≤ torLowKac g β γ h k :=
  Finset.sum_nonneg fun _ _ => (factors g hβ hγ hh _).1

/-- Explicit kinetic energy of a wave in block `b : Block d ν`. -/
def blockKin (g : Gas d) (h : ℝ) [NeZero ν] (ψ : Sector g n) (b : Block d ν) : ℝ :=
  g.K * ∑ σ, ∑ j : Fin n, ∑ a : Fin d,
    ∫ y in {y : Position d n | y j ∈ box h (torLift b)}, ‖ψ.grad σ j a y‖ ^ 2

/-- Outcome probability `P(z) = ∑ i, u.p i * E_{ψ_i}[Q z]` of a smooth measurement `Q`. -/
def measProb {g : Gas d} {L : ℝ} {Z : Type*} [Fintype Z]
    (u : Canonical g (cube d L) n) (Q : Z → Position d n → ℝ) (z : Z) : ℝ :=
  ∑ i, u.p i * Slice.meanPotential (u.wave i) (Q z)

/-- Conditional expectation `E_{ω_z}[f]` of a position observable `f` given outcome `z`. -/
def measMean {g : Gas d} {L : ℝ} {Z : Type*} [Fintype Z]
    (u : Canonical g (cube d L) n) (Q : Z → Position d n → ℝ) (z : Z)
    (f : Position d n → ℝ) : ℝ :=
  (measProb u Q z)⁻¹ * ∑ i, u.p i * Slice.meanPotential (u.wave i) (fun y => Q z y * f y)

/-- Conditional kinetic energy of `ω_z` in block `b : Block d ν`. -/
def measKin {g : Gas d} {h D : ℝ} [NeZero ν] {Z : Type*} [Fintype Z]
    (u : Canonical g (cube d ((ν : ℝ) * h)) n) {Q : Z → Position d n → ℝ}
    (hD : 0 ≤ D) (hQ : ∀ z, Outcome (Q z) D) (z : Z) (b : Block d ν) : ℝ :=
  (measProb u Q z)⁻¹ * ∑ i, u.p i * blockKin g h (Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD)) b

/-- Conditional particle count in block `b`, short-range intra-block energy, and wrapped pair energy. -/
def measNum {g : Gas d} {h : ℝ} [NeZero ν] {Z : Type*} [Fintype Z]
    (u : Canonical g (cube d ((ν : ℝ) * h)) n) (Q : Z → Position d n → ℝ)
    (z : Z) (b : Block d ν) : ℝ :=
  measMean u Q z (number h (torLift b))

def measPhi {g : Gas d} {h : ℝ} [NeZero ν] {Z : Type*} [Fintype Z]
    (u : Canonical g (cube d ((ν : ℝ) * h)) n) (Q : Z → Position d n → ℝ)
    (z : Z) (b : Block d ν) : ℝ :=
  -measMean u Q z (links g.φ h (torLift b) (torLift b))

def measPair {g : Gas d} {β γ h : ℝ} [NeZero ν] {Z : Type*} [Fintype Z]
    (u : Canonical g (cube d ((ν : ℝ) * h)) n) (Q : Z → Position d n → ℝ)
    (z : Z) (b c : Block d ν) : ℝ :=
  -measMean u Q z (links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift c))

/-- Measured canonical state bundle on `cube d (ν * h)` bundling the partial-trace
entropy `S` (zero at `g.T = 0`), strong subadditivity, measurement entropy bound
(Proposition 4.2(a)), single-block corridor lower bound (Lemma 2.2(a)), and
multi-piece shifted corridor gluing bound (Proposition 5.2). -/
structure TorMeasuredSystem (g : Gas d) (β γ h x D : ℝ) [NeZero ν] {Z : Type*} [Fintype Z]
    (u : Canonical g (cube d ((ν : ℝ) * h)) n) (Q : Z → Position d n → ℝ)
    (hD : 0 ≤ D) (hQ : ∀ z, Outcome (Q z) D) (C_cor : ℝ) where
  S : Z → Finset (Block d ν) → ℝ
  ent_empty : ∀ z, S z ∅ = 0
  ent_nonneg : ∀ z A, 0 ≤ S z A
  /-- Strong subadditivity of von Neumann entropy (Lieb–Ruskai 1973; HLS 2009 Prop 14). -/
  ent_ssa : ∀ z (A B : Finset (Block d ν)), S z (A ∪ B) + S z (A ∩ B) ≤ S z A + S z B
  /-- Measurement entropy inequality (Proposition 4.2(a)). -/
  ent_measure : g.T * (∑ i, Real.negMulLog (u.p i)) ≤
    g.T * (∑ z, Real.negMulLog (measProb u Q z)) +
    g.T * (∑ z, measProb u Q z * S z Finset.univ)
  /-- Single-block Dirichlet corridor bound (Lemmas 2.1 and 2.2(a)). -/
  single_block : ∀ z, 0 < measProb u Q z → ∀ b : Block d ν,
    ∀ (c_floor : ℕ → ℝ) (Lc : ℝ), 0 ≤ Lc →
      (∀ k, ∀ w : Canonical g (cube d h) k, w.payoff g.φ 0 ≤ -c_floor k) →
      (∀ k₁ k₂ : ℕ, |c_floor k₁ - c_floor k₂| ≤ Lc * |(k₁ : ℝ) - k₂|) →
      g.T * S z {b} - measKin u hD hQ z b - measPhi u Q z b / 2 ≤
        -measMean u Q z (fun y => c_floor (occupants h (torLift b) y).card) +
          C_cor * (1 + Lc) * h ^ (d - 1)
  /-- Multi-piece shifted corridor gluing bound on `cube d (ν * h)` (Proposition 5.2). -/
  glue_pieces : ∀ (m : ℕ) (idx : Fin m → Z) (sh : Fin m → Block d ν)
    (B : Fin m → Finset (Block d ν)),
    (∀ j, 0 < measProb u Q (idx j)) →
    (∀ j₁ j₂, j₁ ≠ j₂ →
      Disjoint ((B j₁).image (· + sh j₁)) ((B j₂).image (· + sh j₂))) →
    (∑ j : Fin m, (x * (∑ b ∈ B j, measNum u Q (idx j) b) -
        (∑ b ∈ B j, measKin u hD hQ (idx j) b) -
        (∑ b ∈ B j, ∑ c ∈ B j, measPair (β := β) (γ := γ) u Q (idx j) b c) / 2 +
        g.T * S (idx j) (B j))) +
      (∑ j₁ : Fin m, ∑ j₂ : Fin m, if j₁ ≠ j₂ then
        ∑ b ∈ B j₁, ∑ c ∈ B j₂,
          torLowKac g β γ h ((b + sh j₁) - (c + sh j₂)) *
            measNum u Q (idx j₁) b * measNum u Q (idx j₂) c
        else 0) / 2 ≤
      wrapTot g β γ x ((ν : ℝ) * h) +
        C_cor * h ^ (d - 1) * (((ν : ℝ) ^ (d - 1)) + ∑ j : Fin m, ((torBoundary (B j)).card : ℝ))

end QuantumVDW.TwoPhase
