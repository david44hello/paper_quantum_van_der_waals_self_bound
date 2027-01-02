module

public import QuantumVDW.ThermalCost
public import QuantumVDW.PointwiseGround

/-!
# Positive-temperature upper comparison
## version 0.10 — 20261226. Entropy subadditivity is applied to the labeled state before discarding any information about occupations.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Kac
open GridCut Truncate Packing

variable {d n t : ℕ} {g : Gas d} {h α γ B M : ℝ}

def entropyCost (g : Gas d) (h : ℝ) :=
  g.T * Real.log (Canonical.scale d * (h+3)^d) / h^d

lemma entropyCost_limit (g : Gas d) : Tendsto (entropyCost g) atTop (𝓝 0) := by
  have hd : 0 < d := lt_of_lt_of_le (by decide) g.dim
  have ht : Tendsto (fun h : ℝ => h+3) atTop atTop := tendsto_atTop_mono
    (fun x => show x ≤ x+3 by linarith) tendsto_id
  have he := (((Canonical.entropy_per_volume hd).comp ht).mul
    (Canonical.corridor_ratio d 3)).const_mul g.T
  rw [zero_mul,mul_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with h hh
  simp only [Function.comp_apply,entropyCost]
  field_simp

theorem canonical_grid (lim : Published.ThermalLimit g) (ref : Published.ThermalReference g)
    (ssa : Published.FockEntropy g) (hT : 0 < g.T)
    (hv : FiniteRange g.φ B g.r) (hα : 0 ≤ α) (hg : 0 < γ) (h1 : γ*h ≤ 1)
    (hh : g.r ≤ h) (ht : 1 ≤ t) (μ : ℝ)
    (hM : 0 ≤ M) (hm : ∀ i : Fin t, ∀ x, |deriv (window h i) x| ≤ M)
    (u : Canonical g (cube d (t*h)) n) :
    u.payoff (g.potential α γ) μ ≤
      (t*h)^d * (upperValue g α γ h μ + (errorCoeff g B M / h + entropyCost g h)) := by
  have hh1 := g.short.one_le.trans hh
  have hh0 := zero_lt_one.trans_le hh1
  let hw : ∀ a : Fin n → Cell d t, Multiplier (mask h a) 1 (n * (d * M)) :=
    mask_multiplier ht hh1 hM hm
  let w := colored u ht hh1 hw
  obtain ⟨r,hs⟩ := ssa hT (Cell d t) n (h+3) (by linarith) (origin h) w
  let F := floorByCount g h α γ μ
  have hb := Modes.entropy_budget r hs F hT
    (fun z _ _ hp => site_count h z hp) (Canonical.sectors_le (by linarith : 1 ≤ h+3))
    (fun z _ v => site_floor lim ref (adjusted_nn g hα hg hh0) μ hh1 z v)
  erw [Modes.cost_sum w F] at hb
  let C := (t*h)^d * (upperValue g α γ h μ + errorCoeff g B M / h)
  have hc : (∑ i, u.p i * ∑ a, charge g a (mulSmooth (u.wave i) (hw a)) h α γ μ) ≤
      ∑ i, u.p i * (g.energy (g.potential α γ) (u.wave i) - μ*n + C) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (cost_vector hv hα hg h1 hh ht μ hM hm (u.unit i) hw) (u.nonneg i)
  change g.T * (∑ i, Real.negMulLog (u.p i)) ≤
    (∑ i, u.p i * ∑ a, charge g a (mulSmooth (u.wave i) (hw a)) h α γ μ) +
      Fintype.card (Cell d t) * (g.T * Real.log (Canonical.scale d * (h+3)^d)) at hb
  have he := hb.trans (add_le_add hc le_rfl)
  have hid : Fintype.card (Cell d t) * (g.T * Real.log (Canonical.scale d * (h+3)^d)) =
      (t*h)^d * entropyCost g h := by
    rw [show Fintype.card (Cell d t) = t^d by simp [Cell],Nat.cast_pow,mul_pow,entropyCost]
    field_simp
  rw [hid] at he
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,u.trace,
    one_mul] at he
  simp only [Canonical.payoff,Finset.sum_add_distrib,← Finset.mul_sum,mul_sub,Finset.sum_sub_distrib,
    ← Finset.sum_mul,u.trace,one_mul]
  unfold C at he
  linarith

theorem canonical_to_pressure (lim : Published.ThermalLimit g) (hg : 0 < γ) (hh : 1 ≤ h)
    (α μ e : ℝ) (hupper : ∀ t : ℕ, 1 ≤ t → ∀ n, ∀ w : Canonical g (cube d (t*h)) n,
      w.payoff (g.potential α γ) μ ≤ (t*h)^d * e) : g.p α γ μ ≤ e := by
  have hd : 0 < d := lt_of_lt_of_le (by decide) g.dim
  have ht : Tendsto (fun t : ℕ => (t:ℝ)*h) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (zero_lt_one.trans_le hh)
  have h0 := (((Canonical.entropy_per_volume hd).comp ht).const_mul g.T).const_add e
  rw [mul_zero,add_zero] at h0
  refine le_of_tendsto_of_tendsto (((gas_pressures lim α hg).2 μ).comp ht) h0 ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with t ht
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hL := one_le_mul_of_one_le_of_one_le ht' hh
  have hLp := zero_lt_one.trans_le hL
  let V := Canonical.scale d * (t*h)^d
  change sSup (payoffs g (g.potential α γ) μ (t*h)) / (t*h)^d ≤ e + g.T * (Real.log V / (t*h)^d)
  rw [div_le_iff₀ (by positivity),add_mul,mul_assoc,div_mul_cancel₀ _ (by positivity : (t*h)^d ≠ 0),
    mul_comm e]
  refine csSup_le ⟨0,zero_mem_payoffs _ _ _ _⟩ ?_
  rintro _ ⟨u,rfl⟩
  exact u.grand_upper _ _ _ (hupper t ht) (Canonical.sectors_le hL)

theorem thermal_grid (lim : Published.ThermalLimit g) (ref : Published.ThermalReference g)
    (ssa : Published.FockEntropy g) (hT : 0 < g.T) : UpperGrid g := by
  obtain ⟨B,hB⟩ := g.short.finiteRange
  obtain ⟨M,hM,hm⟩ := exists_window_bound
  have he : Tendsto (fun h : ℝ => errorCoeff g B M / h) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine ⟨fun h => errorCoeff g B M / h + entropyCost g h,
    by simpa using he.add (entropyCost_limit g),?_⟩
  intro h hh α hα γ hg h1 μ
  exact canonical_to_pressure lim hg (g.short.one_le.trans hh) α μ _
    (fun t ht _ => canonical_grid lim ref ssa hT hB hα.le hg h1 hh ht μ hM (hm t h))

end QuantumVDW.Kac
