module

public import QuantumVDW.PointwiseLower

/-!
# Reference free energy per cell
## version 0.10 — 20261226. Translate the localized wave into an open cube, add a corridor, and use the dual pressure inequality.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Kac
open GridCut

variable {d n t : ℕ} {g : Gas d} {α γ L h : ℝ}

lemma reference_bound (lim : Published.ThermalLimit g)
    (hL : 0 < L) (w : Canonical g (cube d L) n) (μ : ℝ) :
    w.payoff g.φ μ ≤ g.pressure g.φ μ * (L + g.r)^d := by
  have hr := zero_le_one.trans g.short.one_le
  have hh : 0 < L+g.r := by positivity
  have h1 := pressure_lower lim le_rfl (inv_pos.mpr hh) hL
    (inv_mul_cancel₀ hh.ne').le w μ
  have he : g.potential 0 (L+g.r)⁻¹ = g.φ := by ext x; simp [Gas.potential]
  apply (div_le_iff₀ (by positivity)).mp
  simpa [Gas.p,he,gain] using h1

lemma reference_shift (ref : Published.ThermalReference g) (lim : Published.ThermalLimit g)
    (hα : 0 ≤ α) (μ ρ : ℝ) :
    g.pressure g.φ (μ + α*ρ) ≤ pv g.reference α μ + α/2 * ρ^2 := by
  have had := reference_domain (strict_trials g) ref
  obtain ⟨r,hr⟩ := had.exists_mx 0 (μ+α*ρ)
  have he := zero_attraction ref lim 1 (μ+α*ρ)
  have h0 : g.potential 0 1 = g.φ := by ext x; simp [Gas.potential]
  rw [Gas.p,h0,had.pv_eq hr] at he
  linarith [had.le_pv α μ hr.1,mul_nonneg hα (sq_nonneg (ρ-r))]

theorem canonical_bound (ref : Published.ThermalReference g) (lim : Published.ThermalLimit g)
    (hα : 0 ≤ α) (μ : ℝ) (hL : 0 < L) (w : Canonical g (cube d L) n) :
    w.payoff g.φ μ + α / (2 * (L+g.r)^d) * (n:ℝ)^2 ≤ pv g.reference α μ * (L+g.r)^d := by
  let V := (L+g.r)^d
  have hr := zero_le_one.trans g.short.one_le
  have hV : 0 < V := by unfold V; positivity
  have hb := (reference_bound lim hL w (μ + α * (n / V))).trans
    (mul_le_mul_of_nonneg_right (reference_shift ref lim hα μ (n / V)) hV.le)
  rw [Canonical.change_mu] at hb
  change w.payoff g.φ μ + α / (2 * V) * (n:ℝ)^2 ≤ pv g.reference α μ * V
  have he : α * (n / V) * n - α/2 * ((n:ℝ)/V)^2 * V = α / (2*V) * (n:ℝ)^2 := by
    field_simp
    ring
  change w.payoff g.φ μ + α * (n / V) * n ≤
    (pv g.reference α μ + α/2 * ((n:ℝ)/V)^2) * V at hb
  linarith

def room (d : ℕ) (R h : ℝ) := (h + 3 + R)^d

def floorEnergy (g : Gas d) (h α μ n : ℝ) :=
  μ * n + α / (2 * room d g.r h) * n^2 - pv g.reference α μ * room d g.r h

theorem energy_cell (ref : Published.ThermalReference g) (lim : Published.ThermalLimit g)
    (hα : 0 ≤ α) (μ : ℝ) (hh : 1 ≤ h) (z : Cell d t) {ψ : Sector g n}
    (hψ : g.normalized {x | Fits h z x} ψ) : floorEnergy g h α μ n ≤ g.energy g.φ ψ := by
  let a : Pt d := fun j => 1 - (z j).val * h
  have hsub : translated {x | Fits h z x} a ⊆ cube d (h+3) := by
    intro y hy j _
    have he : Fits h z (y-a) := hy
    have hb := he j
    simp only [Pi.sub_apply,a] at hb
    constructor <;> linarith [hb.1,hb.2]
  have hu := normalized_mono (normalized_shift hψ a) hsub
  have hb := canonical_bound ref lim hα μ (by linarith : 0 < h+3) (Canonical.pure hu)
  rw [Canonical.pure_payoff,energy_shift] at hb
  unfold floorEnergy room
  linarith

end QuantumVDW.Kac
