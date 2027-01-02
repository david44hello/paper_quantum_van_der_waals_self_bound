module

public import QuantumVDW.RetainedMass
public import QuantumVDW.DomainBinding

/-!
# Reduction of the two ground-state theorems to splitting a finite wave
## version 0.10 — 20261226. Gluing and the isoperimetric bound are proved for finite pieces. Constructing the random cut with the required properties remains open.
-/

@[expose] public section
open Set Filter Topology
noncomputable section
namespace QuantumVDW.Glue
open Torus Domains
variable {d n : ℕ} {g : Gas d} {α γ h r x μ E W c s ε η δ : ℝ}

structure Piece (g : Gas d) (n : ℕ) where
  count : ℕ
  wave : Fin count → Sector g n
  unit : ∀ i, g.normalized univ (wave i)
  law : Law (Fin count)
  domain : Fin count → Finset (Site d)
  wall : ℝ

def Piece.price (P : Piece g n) (α γ h x r : ℝ) :=
  corrected g α γ h x r P.wave P.law P.domain

structure Cut (P : Piece g n) (α γ h x r η c E : ℝ) : Prop where
  many : (n:ℝ)/2 ≤ retained P.wave h P.law P.domain
  dense : Dense g r h η P.wave P.law P.domain
  boundary : WallBound g α γ h P.law P.domain P.wall
  split : -P.price α γ h x r + c * h^d * P.wall ≤ E

/-- A single outstanding existence problem for Sections 7.1–7.4 and the split in 7.5.
The absolute error may be sent to zero at fixed wave, range, and mesh. No pressure,
thermodynamic limit, surface lower bound or spectral assertion is assumed here. -/
def Splitting (g : Gas d) (α μ r : ℝ) : Prop :=
  ∃ c > 0, ∀ η > 0, ∀ δ₀ > 0, ∃ δ > 0, δ ≤ δ₀ ∧
    ∃ τ > 0, ∃ s > 0, ∃ b > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ x : ℝ, |x-μ| ≤ τ → ∀ n : ℕ, b ≤ γ^d*n →
    ∀ L : ℝ, 0 < L → ∀ ψ : Sector g n, g.normalized (cube d L) ψ →
      g.energy (g.potential α γ) ψ - x*n ≤ s*n → ∀ ζ > 0, ∃ P : Piece g n,
        Cut P α γ (δ/γ) x r η c (g.energy (g.potential α γ) ψ - x*n + ζ)

lemma volume_bound {P : Piece g n} (H : Cut P α γ h x r η c E)
    (hh : 0 < h) (hn : 0 < n) (hη : 0 < η) (he : η ≤ ε) (hr : ε < r) :
    0 < mass P.law P.domain ∧ mass P.law P.domain * h^d ≤ n/(r-ε) := by
  have hm : 0 ≤ mass P.law P.domain := P.law.nonnegative fun _ => Nat.cast_nonneg _
  have hz := mean_error P.unit (ρ := r*h^d) (η := η*h^d) (by positivity)
    (w := P.law) (S := P.domain) (h := h) H.dense
  change |retained P.wave h P.law P.domain - _| ≤ _ at hz
  have hp : 0 < retained P.wave h P.law P.domain := (by positivity : 0 < (n:ℝ)/2).trans_le H.many
  have hu : retained P.wave h P.law P.domain ≤ n :=
    (P.law.mono fun i => sum_population hh (P.unit i) (P.domain i)).trans_eq (P.law.constant _)
  constructor
  · refine hm.lt_of_ne ?_
    intro heq
    rw [← heq] at hz
    linarith [(abs_le.mp hz).2]
  · rw [le_div_iff₀ (sub_pos.mpr hr)]
    linarith [(abs_le.mp hz).1,mul_le_mul_of_nonneg_right he
      (mul_nonneg (pow_pos hh d).le hm)]

lemma cut_bound {P : Piece g n} (H : Cut P α γ h x r η c E)
    (hh : 1 ≤ h) (hn : 0 < n) (hη : 0 < η) (he : η ≤ ε) (hr : ε < r)
    (hc : 0 < c) (hp : 0 ≤ g.p α γ x)
    (hglue : 0 < mass P.law P.domain → P.price α γ h x r ≤
      mass P.law P.domain * h^d * g.p α γ x + c/2 * h^d * P.wall) :
    c/2 * surfacePrice d * h * (n:ℝ)^power d ≤ E + n/(r-ε) * g.p α γ x := by
  have h0 := zero_lt_one.trans_le hh
  obtain ⟨hm,hl⟩ := volume_bound H h0 hn hη he hr
  have hb := (edge_bound hh P.unit hn H.many).trans
    (mul_le_mul_of_nonneg_left H.boundary.boundary (pow_pos h0 d).le)
  linarith [H.split, hglue hm, mul_le_mul_of_nonneg_right hl hp,
    mul_le_mul_of_nonneg_left hb hc.le]

lemma cut_dense_mono {P : Piece g n} (H : Cut P α γ h x r η c E)
    (hh : 0 < h) (hη : 0 < η) {η' : ℝ} (he : η ≤ η') :
    Dense g r h η' P.wave P.law P.domain := by
  have hm : 0 ≤ mass P.law P.domain := P.law.nonnegative fun _ => Nat.cast_nonneg _
  exact le_trans H.dense (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right he (by positivity)) _) hm)

end QuantumVDW.Glue
