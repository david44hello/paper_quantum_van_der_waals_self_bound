module

public import QuantumVDW.CanonicalTiling
public import QuantumVDW.Assembly

/-!
# Lower pressure comparison on a finite grid
## version 0.10 — 20261226. Only the short force is used in the tensor product. The attraction bound holds on its entire support.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Kac

variable {d n m k : ℕ} {g : Gas d} {α γ L h : ℝ}

lemma mean_lower {N : ℕ} {ψ : Sector g N} {D : Set (Pt d)}
    (hp : g.normalized D ψ) (hg : 0 < γ) {c : ℝ}
    (h : ∀ σ, ∀ᵐ x, ψ.val σ x ≠ 0 → c ≤ interaction (scaled g.J γ) x) :
    c ≤ ψ.pair (scaled g.J γ) := by
  have hs : ∀ σ, ∀ᵐ x, ψ.val σ x ≠ 0 → separated x :=
    fun σ => (hp.2.1 σ).mono fun _ hx hne => (hx hne).1
  have hi := scaled_int (g := g) hg hs
  calc c = c * ψ.mass := by rw [hp.1,mul_one]
    _ ≤ _ := by
      rw [Wave.mass,Finset.mul_sum,Wave.pair]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [← integral_const_mul]
      refine integral_mono_ae ((Packing.integrable_norm_sq ψ σ).const_mul _) (hi σ) ?_
      filter_upwards [h σ] with x hx
      by_cases hne : ψ.val σ x = 0
      · simp [hne]
      · exact mul_le_mul_of_nonneg_right (hx hne) (sq_nonneg _)

theorem filled_payoff (hα : 0 ≤ α) (hg : 0 < γ) (hh : 1 ≤ h) (h1 : γ*h ≤ 1)
    (hm : 4 / (γ*h) + 1 ≤ m) {D : Set (Pt d)}
    {u : Canonical g D ((k+2*m)^d*n)}
    (hu : ∀ i σ, ∀ᵐ x, (u.wave i).val σ x ≠ 0 → filled (k+2*m) n h x) (μ : ℝ) :
    u.payoff g.φ μ + α * rebate d (k+2*m) k n g.J γ h ≤ u.payoff (g.potential α γ) μ := by
  let c := rebate d (k+2*m) k n g.J γ h
  have hc (i) : c ≤ (u.wave i).pair (scaled g.J γ) :=
    mean_lower (u.unit i) hg fun σ => (hu i σ).mono fun x hx hne => lower g.long hg hh h1 hm (hx hne)
  have ha : α * c = ∑ i, u.p i * (α*c) := by rw [← Finset.sum_mul,u.trace,one_mul]
  change _ + α*c ≤ _
  rw [ha, Canonical.payoff, Canonical.payoff, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hs : ∀ σ, ∀ᵐ x, (u.wave i).val σ x ≠ 0 → separated x :=
    fun σ => ((u.unit i).2.1 σ).mono fun _ hx hne => (hx hne).1
  rw [energy_eq (g := g) hg hs α]
  linarith [mul_le_mul_of_nonneg_left (hc i) (mul_nonneg (u.nonneg i) hα)]

theorem lower_grid (lim : Published.ThermalLimit g) (hα : 0 ≤ α) (hg : 0 < γ)
    (hL : 0 < L) (h1 : γ * (L + g.r) ≤ 1) (hm : 4 / (γ*(L+g.r)) + 1 ≤ m)
    (w : Canonical g (cube d L) n) (μ : ℝ) (hk : 0 < k) :
    (↑(k+2*m) : ℝ)^d * w.payoff g.φ μ +
      α * rebate d (k+2*m) k n g.J γ (L + g.r) ≤
      g.tot (g.potential α γ) μ (↑(k+2*m) * (L + g.r)) := by
  obtain ⟨u,he,hu⟩ := filled_canonical hL g.short w μ (k+2*m)
  have hh := g.short.one_le.trans (le_add_of_nonneg_left hL.le)
  have hpos : 0 < (↑(k+2*m):ℝ) * (L + g.r) := by positivity
  rw [← he]
  exact (filled_payoff hα hg hh h1 hm hu μ).trans
    (u.payoff_le ((gas_pressures lim α hg).1 μ _ hpos))

end QuantumVDW.Kac
