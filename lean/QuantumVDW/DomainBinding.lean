module

public import QuantumVDW.DomainBound
public import QuantumVDW.Reductions

/-!
# Ground-state consequences of the finite domain construction
## version 0.10 — 20261226. One comparison for arbitrary finite trials implies both the right slope and the lower surface bound.
-/

@[expose] public section
open Filter Topology Set
noncomputable section
namespace QuantumVDW.Domains
variable {d : ℕ} {g : Gas d} {α γ μ r ε z τ k b : ℝ}

lemma secant (hg : 0 < γ) (hz : Tendsto (fun n : ℕ => g.E α γ n / n) atTop (𝓝 z))
    (ha : 0 < r-ε) (hk : 0 < k) {x : ℝ}
    (h : ∀ n : ℕ, b ≤ γ^d * n →
      k * surfaceScale d γ n ≤ g.E α γ n - x*n + n/(r-ε) * g.p α γ x) :
    (r-ε) * (x-z) ≤ g.p α γ x := by
  have hlim : x - g.p α γ x / (r-ε) ≤ z := by
    refine ge_of_tendsto hz ?_
    have ht : Tendsto (fun n : ℕ => γ^d * n) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ge_atTop b)] with n hn hbn
    rw [le_div_iff₀ (by positivity)]
    have hp : 0 ≤ k * surfaceScale d γ n := by unfold surfaceScale; positivity
    have he := hp.trans (h n hbn)
    rw [show n / (r-ε) * g.p α γ x = g.p α γ x / (r-ε) * n by ring] at he
    linarith
  rw [← le_div_iff₀' ha]
  linarith

lemma edge_slope (data : SelfBoundData g α μ r) (hg : 0 < γ) (hεr : ε < r)
    (hk : 0 < k) (hpos : 0 < τ)
    (hz : |z-μ| ≤ τ/2) (hzero : g.p α γ z = 0)
    (hl : Tendsto (fun n : ℕ => g.E α γ n / n) atTop (𝓝 z))
    (h : ∀ x : ℝ, |x-μ| ≤ τ → ∀ n : ℕ, b ≤ γ^d * n →
      k * surfaceScale d γ n ≤ g.E α γ n - x*n + n/(r-ε) * g.p α γ x) :
    r-ε ≤ rightSlope (g.p α γ) z := by
  have hp := (ground_pressure_limit g data.temp α hg).convex
  have hd := Pressure.right hp z
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (by simp : z ∉ Ioi z)).mp hd
  refine ge_of_tendsto hs ?_
  filter_upwards [Ioo_mem_nhdsGT (show z < z+τ/2 by linarith)] with x hx
  have hx' : |x-μ| ≤ τ := by
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,(abs_le.mp hz).1,(abs_le.mp hz).2]
  rw [slope_def_field]
  change r-ε ≤ (g.p α γ x - g.p α γ z) / (x-z)
  rw [hzero,sub_zero,le_div_iff₀ (sub_pos.mpr hx.1)]
  exact secant hg hl (sub_pos.mpr hεr) hk (h x hx')

theorem binding_at (data : SelfBoundData g α μ r) (h : Joint g α μ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∃ z : ℝ, |z-μ| ≤ ε ∧ BindingAt (g.p α γ) (g.E α γ) z r ε := by
  have hr := (scalarBasic _ _ (ground_reference g data.temp) _ _ _ _ data.nondegenerate.toKinkWith).2.1
  let η := min ε (r/2)
  have hη : 0 < η := lt_min hε (half_pos hr)
  have hηr : η < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
  obtain ⟨τ,hτ,k,hk,b,-,γ₁,hγ₁,h1⟩ := h η hη hηr
  obtain ⟨γ₂,hγ₂,h2⟩ := vacuum_upper_slope data (min ε (τ/2)) (lt_min hε (half_pos hτ))
  refine ⟨min γ₁ γ₂,lt_min hγ₁ hγ₂,fun γ hγ hg => ?_⟩
  obtain ⟨z,hz,hz0,he,hb,hl,hd,hu⟩ := h2 γ hγ (le_min_iff.mp hg).2
  have hz' := fun x => (he x).mpr
  have hlow := edge_slope data hγ hηr hk hτ (le_min_iff.mp hz).2
    (hz' _ le_rfl) hl (h1 γ hγ (le_min_iff.mp hg).1)
  have ht : r-ε ≤ rightSlope (g.p α γ) z :=
    (sub_le_sub_left (min_le_left ε (r/2)) r).trans hlow
  refine ⟨z,(le_min_iff.mp hz).1,hz0,hz',⟨_,hd,abs_le.mpr ?_⟩,?_,hb,hl⟩
  · constructor <;> linarith [min_le_left ε (τ/2)]
  · exact fun ρ hρ => vacuum_dual (ground_pressure_limit g data.temp α hγ).convex hz' hd ρ
      ⟨hρ.1,hρ.2.trans ht⟩

/-- Conditional assembly. The finite domain comparison, including
its construction from an arbitrary bounded trial, remains open. -/
theorem ground_results (g : Gas d) (rellich : Published.Rellich)
    (h : ∀ α μ r, SelfBoundData g α μ r → Construction g α μ r) : SelfBinding g ∧ Drop g := by
  have hj := fun α μ r (data : SelfBoundData g α μ r) => joint data (h α μ r data)
  have binding : SelfBinding g := fun α μ r data => binding_at data (hj α μ r data)
  refine ⟨binding,drop_of_estimates binding (fun α _ _ hγ => subadditive_energy g α hγ) ?_ ?_
    (fun α _ _ _ => spectral_binding g α rellich)⟩
  · exact fun α μ r data => lower_of_large binding data
      (large_of_tail data (tail data (hj α μ r data)))
  · exact fun α μ r data => good_of_bulk data
      (bulk_of_cut binding data (GridCut.cube_cut g data.strength data.repulsive))

end QuantumVDW.Domains
