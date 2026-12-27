module

public import QuantumVDW.Payment
public import QuantumVDW.Comparison

/-!
# Mean density cost under the actual trial wave
## version 0.10 — 20261226. The probability of an assignment is the squared mass of its localized wave. The error is proportional to particle number.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Wide
open GridCut Kac Truncate QuantumVDW.Localization

variable {d n t : ℕ} {g : Gas d} {α γ μ r h c B : ℝ}

def law {ψ : Sector g n} (hp : g.normalized (cube d (t*(h*h))) ψ)
    (hh : 1 ≤ h) (ht : 1 ≤ t)
    {D : ℝ} (hw : ∀ a : Fin n → Cell d t, Multiplier (cut h h a) 1 D) : Law (Fin n → Cell d t) where
  weight a := (mulSmooth ψ (hw a)).mass
  nonneg _ := mass_nonneg _
  total := (sum_mass hw (squares h ht hh) ψ).trans hp.1

theorem mean_payment (data : SelfBoundData g α μ r) (hl : LocalBound g α μ r c)
    (hg : 0 < γ) (hh : 1 ≤ h) (ht : 1 ≤ t)
    (hb : ∀ i : Fin t, ∀ x, |deriv (window h i) x| ≤ B)
    {ψ : Sector g n} (hp : g.normalized (cube d (t*(h*h))) ψ)
    {D : ℝ} (hw : ∀ a : Fin n → Cell d t, Multiplier (cut h h a) 1 D) :
    (law hp hh ht hw).mean (payment g α r c h γ) ≤
      g.energy (g.potential α γ) ψ - μ * n + error g α B h γ * n := by
  let w := law hp hh ht hw
  have hi (a : Fin n → Cell d t) :
      w.weight a * (μ * n + payment g α r c h γ a - loss g α h γ * n) ≤
      g.energy (g.potential α γ) (mulSmooth ψ (hw a)) := by
    rw [mul_comm]
    exact piece_payment data hl hg hh a hp (hw a)
  obtain ⟨_,hu⟩ := g.finite_potential α hg
  obtain ⟨_,hv⟩ := hu.finiteRange
  have hint := pairIntegrable_of_finiteRange hv hu.measurable ψ
    (fun σ => (hp.2.1 σ).mono fun _ hx hne => (hx hne).1)
  have hs : (w.mean fun a => μ * n + payment g α r c h γ a - loss g α h γ * n) ≤
      ∑ a, g.energy (g.potential α γ) (mulSmooth ψ (hw a)) :=
    Finset.sum_le_sum fun a _ => hi a
  rw [Law.sub,Law.add,Law.constant,Law.constant,sum_energy g _ hw (squares h ht hh) ψ hint] at hs
  have hc := mul_le_mul_of_nonneg_left (cost_per_particle ht hh hb h hp hw) g.kinetic_pos.le
  change w.mean _ ≤ _
  unfold error
  linarith

/-- For a normalized state the mean cost controls the mass in cells below a chosen density. -/
def thinMass (g : Gas d) (r ε h : ℝ) (a : Fin n → Cell d t) :=
  ∑ b, if count a b / vol g h ≤ r-ε then count a b else 0

lemma thin_payment (g : Gas d) (hh : 0 < h) (hc : 0 < c) (hα : 0 < α)
    (hg : 0 < γ) (h1 : γ*h*h ≤ 1) {ε : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (a : Fin n → Cell d t) :
    c * min 1 (ε^2 / r) * thinMass g r ε h a ≤ payment g α r c h γ a := by
  let θ := min 1 (ε^2 / r)
  have ht : 0 < θ := lt_min one_pos (by positivity)
  have hv := vol_pos g hh
  have hn := gap_nonneg a g.long (by positivity) h1
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) hn)
  unfold thinMass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  let ρ := count a b / vol g h
  have hp : 0 ≤ ρ := div_nonneg (count_nonneg _ _) hv.le
  have he : count a b = vol g h * ρ := (mul_div_cancel₀ _ hv.ne').symm
  by_cases hthin : ρ ≤ r-ε
  · have hl : θ * ρ ≤ pay r ρ := by
      refine le_min (mul_le_of_le_one_left hp (min_le_left _ _)) ?_
      have h2 := mul_le_mul (min_le_right 1 (ε^2/r)) (show ρ ≤ r by linarith) hp (by positivity)
      rw [div_mul_cancel₀ _ hr.ne'] at h2
      exact h2.trans (by nlinarith)
    rw [ite_eq_left hthin]
    change c * θ * count a b ≤ c * vol g h * pay r ρ
    rw [he]
    linarith [mul_le_mul_of_nonneg_left hl (mul_pos hc hv).le]
  · rw [ite_eq_right hthin,mul_zero]
    exact mul_nonneg (mul_pos hc hv).le (pay_nn hp _)

end QuantumVDW.Wide
