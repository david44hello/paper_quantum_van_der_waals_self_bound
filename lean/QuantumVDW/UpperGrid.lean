module

public import QuantumVDW.CellCharge

/-!
# Pressure upper bounds from localization
## version 0.10 — 20261226. After summing over all assignments the kinetic and short-force errors are of surface order.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Kac
open Slice GridCut Packing Truncate QuantumVDW.Localization

variable {d n t : ℕ} {g : Gas d} {h α γ B M : ℝ}

def errorCoeff (g : Gas d) (B M : ℝ) :=
  (siteBound d B g.r + g.K * (d * (3*M^2))) * (d * stripBound d) * g.r

def upperValue (g : Gas d) (α γ h μ : ℝ) :=
  pv g.reference (adjusted g α γ h) μ * (room d g.r h / h^d)

lemma sum_cost (g : Gas d) (hh : 0 < h) (B M t : ℝ) :
    (d * stripBound d * t^d * (h^(d-1) / g.r⁻¹)) *
      (siteBound d B g.r + g.K * (d * (3*M^2))) =
      (t*h)^d * (errorCoeff g B M / h) := by
  have hd : h^d = h^(d-1)*h := by
    have := g.dim
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
  rw [mul_pow,hd,div_inv_eq_mul,errorCoeff]
  field_simp

lemma grid_payoff (lim : Published.ThermalLimit g) (ref : Published.ThermalReference g)
    (hv : FiniteRange g.φ B g.r) (hα : 0 ≤ α) (hg : 0 < γ) (h1 : γ*h ≤ 1)
    (hh : g.r ≤ h) (ht : 1 ≤ t) (μ : ℝ)
    (hM : 0 ≤ M) (hm : ∀ i : Fin t, ∀ x, |deriv (window h i) x| ≤ M)
    {ψ : Sector g n} (hp : g.normalized (cube d (t*h)) ψ) :
    μ * n - g.energy (g.potential α γ) ψ ≤
      (t*h)^d * (upperValue g α γ h μ + errorCoeff g B M / h) := by
  have hh1 := g.short.one_le.trans hh
  have hh0 := zero_lt_one.trans_le hh1
  have hw : ∀ a : Fin n → Cell d t, Multiplier (mask h a) 1 (n * (d * M)) :=
    mask_multiplier ht hh1 hM hm
  have hsum := mask_sq (d := d) (n := n) ht hh1
  have hi := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    assignment_energy lim ref hv hα hg h1 hh ht μ hp (hw a)
  obtain ⟨_,hu⟩ := g.finite_potential α hg
  obtain ⟨_,hF⟩ := hu.finiteRange
  have hint := pairIntegrable_of_finiteRange hF hu.measurable ψ
    (fun σ => (hp.2.1 σ).mono fun _ hx hne => (hx hne).1)
  rw [← Finset.mul_sum,sum_mass hw hsum ψ,hp.1,mul_one,sum_energy g _ hw hsum ψ hint] at hi
  have hr := zero_lt_one.trans_le g.short.one_le
  have hc := grid_kinetic hp ht (inv_pos.mpr hr) (inv_le_one_of_one_le₀ g.short.one_le)
    (by simpa using hh : (g.r⁻¹)⁻¹ ≤ h) hM hm
  have he : (t*h)^d * upperValue g α γ h μ = (t:ℝ)^d * rawUpper g α γ h μ := by
    rw [mul_pow,upperValue,rawUpper]
    field_simp
  rw [mul_add,he,← sum_cost g hh0]
  unfold lost sizeCost at hi
  unfold sizeCost at hc
  linarith [mul_le_mul_of_nonneg_left hc g.kinetic_pos.le]

/-- An error per volume which vanishes as the reference cells grow. -/
def UpperGrid (g : Gas d) : Prop :=
  ∃ E : ℝ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ h : ℝ, g.r ≤ h → ∀ α : ℝ, 0 < α →
    ∀ γ : ℝ, 0 < γ → γ*h ≤ 1 → ∀ μ : ℝ, g.p α γ μ ≤ upperValue g α γ h μ + E h

lemma grid_to_pressure (lim : Published.ThermalLimit g) (hg : 0 < γ) (hh : 0 < h)
    (α μ e : ℝ) (hupper : ∀ t : ℕ, 1 ≤ t → ∀ w : Mixture g (t*h),
      w.payoff (g.potential α γ) μ ≤ (t*h)^d * e) : g.p α γ μ ≤ e := by
  have ht : Tendsto (fun t : ℕ => (t:ℝ)*h) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hh
  refine le_of_tendsto (((gas_pressures lim α hg).2 μ).comp ht) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with t ht
  have : 0 < t := ht
  change sSup (payoffs g (g.potential α γ) μ (t*h)) / (t*h)^d ≤ e
  rw [div_le_iff₀ (by positivity),mul_comm e]
  refine csSup_le ⟨0,zero_mem_payoffs _ _ _ _⟩ ?_
  rintro _ ⟨w,rfl⟩
  exact hupper t ht w

theorem ground_grid (hT : g.T = 0) : UpperGrid g := by
  obtain ⟨B,hB⟩ := g.short.finiteRange
  obtain ⟨M,hM,hm⟩ := exists_window_bound
  have lim : Published.ThermalLimit g := fun h => False.elim (hT.not_gt h)
  have ref : Published.ThermalReference g := fun h => False.elim (hT.not_gt h)
  refine ⟨fun h => errorCoeff g B M / h,tendsto_const_nhds.div_atTop tendsto_id,?_⟩
  intro h hh α hα γ hg h1 μ
  refine grid_to_pressure lim hg ((zero_lt_one.trans_le g.short.one_le).trans_le hh) _ _ _
    (fun t ht w => w.payoff_le_of_pure hT ?_)
  exact fun _ _ hp => grid_payoff lim ref hB hα.le hg h1 hh ht μ hM (hm t h) hp

end QuantumVDW.Kac
