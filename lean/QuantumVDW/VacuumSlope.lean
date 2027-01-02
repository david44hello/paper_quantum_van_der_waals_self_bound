module

public import QuantumVDW.VacuumThreshold
public import QuantumVDW.BulkTrials

/-!
# Right slope at the vacuum threshold
## version 0.10 — 20261226. The upper estimate follows from the pressure limit. For the lower estimate it suffices to pack dense near-minimizers.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW
variable {d : ℕ} {g : Gas d} {α μ r : ℝ}

theorem vacuum_upper_slope (data : SelfBoundData g α μ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∃ z : ℝ, |z - μ| ≤ ε ∧ z < 0 ∧ (∀ x : ℝ, g.p α γ x = 0 ↔ x ≤ z) ∧
        (∀ n : ℕ, z * n ≤ g.E α γ n) ∧ Tendsto (fun n : ℕ => g.E α γ n / n) atTop (𝓝 z) ∧
        HasDerivWithinAt (g.p α γ) (rightSlope (g.p α γ) z) (Ioi z) z ∧
        rightSlope (g.p α γ) z ≤ r + ε := by
  obtain ⟨u,hu,ht⟩ := Endpoints.endpoint_slopes_self (ground_reference g data.temp)
    data.nondegenerate ε hε
  let t := min u (1/2)
  have ht0 : 0 < t := lt_min hu (by norm_num)
  obtain ⟨δ,hδ,hclose⟩ := ht t ht0 (min_le_left _ _)
  obtain ⟨γ₁,hγ₁,h1⟩ := ground_local_uniform data.temp α data.strength μ δ hδ
  obtain ⟨γ₂,hγ₂,h2⟩ := theorem_1_3c data (min ε t) (lt_min hε ht0)
  refine ⟨min γ₁ γ₂,lt_min hγ₁ hγ₂,fun γ hγ hg => ?_⟩
  obtain ⟨z,hz,hz0,he,hb,hl⟩ := h2 γ hγ (le_min_iff.mp hg).2
  have hc := (ground_pressure_limit g data.temp α hγ).convex
  refine ⟨z,(le_min_iff.mp hz).1,hz0,he,hb,hl,Pressure.right hc z,?_⟩
  have hh := hclose (g.p α γ) hc (fun x hx => h1 γ hγ (le_min_iff.mp hg).1 α data.strength
    (by simp) x (hx.trans (by linarith [show t ≤ 1/2 from min_le_right _ _])))
  have hz' : z ≤ μ+t := by linarith [(abs_le.mp (le_min_iff.mp hz).2).2]
  exact (Pressure.monoR hc hz').trans hh.2.2.2

/-- The desired lower density is measured including the empty corridor
needed between copies of a finite-volume state. -/
def DenseTrialsAt (g : Gas d) (v : Pt d → ℝ) (R z a : ℝ) : Prop :=
  ∀ η > 0, ∃ L > 0, ∃ n : ℕ, ∃ ψ : Sector g n, g.normalized (cube d L) ψ ∧
    a * (L + R)^d ≤ n ∧ g.energy v ψ - z*n ≤ η * (L + R)^d

theorem slope_of_trials {v : Pt d → ℝ} {R z a : ℝ} (hT : g.T = 0)
    (hv : IsShortForce v R) (hz : g.pressure v z = 0)
    (h : DenseTrialsAt g v R z a) : a ≤ rightSlope (g.pressure v) z := by
  have hr := zero_le_one.trans hv.one_le
  obtain ⟨_,hB⟩ := hv.finiteRange
  have hc := (actual_ground_limit hT hv).1.convex
  have hd := Pressure.right hc z
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (by simp : z ∉ Ioi z)).mp hd
  refine ge_of_tendsto hs ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : z < x := hx
  rw [slope_def_field,hz,sub_zero,le_div_iff₀ (sub_pos.mpr hx')]
  apply le_of_forall_pos_le_add
  intro η hη
  obtain ⟨L,hL,n,ψ,hψ,h1,h2⟩ := h η hη
  have he := cube_trial_bound hT hr (stable_cubes hB hv.one_le g)
    (Tiling.cube_copies hr (join_waves g hv)) x hL hψ
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (L+R)^d)
  linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hx'.le)]

theorem binding_from_dense_trials
    (data : SelfBoundData g α μ r)
    (trials : ∀ ε > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ z : ℝ,
      Tendsto (fun n : ℕ => g.E α γ n / n) atTop (𝓝 z) →
      ∃ R : ℝ, IsShortForce (g.potential α γ) R ∧
        DenseTrialsAt g (g.potential α γ) R z (r-ε))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∃ z : ℝ, |z-μ| ≤ ε ∧ BindingAt (g.p α γ) (g.E α γ) z r ε := by
  obtain ⟨γ₁,hγ₁,h1⟩ := trials ε hε
  obtain ⟨γ₂,hγ₂,h2⟩ := vacuum_upper_slope data ε hε
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hg => ?_⟩
  obtain ⟨z,hz,hz0,he,hb,hl,hd,hu⟩ := h2 γ hγ (le_min_iff.mp hg).2
  obtain ⟨R,hR,ht⟩ := h1 γ hγ (le_min_iff.mp hg).1 z hl
  have hv : r-ε ≤ rightSlope (g.p α γ) z := slope_of_trials data.temp hR ((he z).mpr le_rfl) ht
  have hz' := fun x => (he x).mpr
  refine ⟨z,hz,hz0,hz',⟨_,hd,abs_le.mpr ⟨by linarith,by linarith⟩⟩,?_,hb,hl⟩
  exact fun ρ hρ => vacuum_dual (ground_pressure_limit g data.temp α hγ).convex hz' hd ρ
    ⟨hρ.1,hρ.2.trans hv⟩

end QuantumVDW
