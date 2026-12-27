module

public import QuantumVDW.DenseSplit

/-!
# Consequences of a finite-wave splitting estimate
## version 0.10 — 20261226. The finite-width corridors, averaging, pressure limit, boundary price and two ground-state deductions use no further comparison assumptions.
-/

@[expose] public section
open Set Filter Topology
noncomputable section
namespace QuantumVDW.Glue
open Domains Torus
variable {d n : ℕ} {g : Gas d} {α γ h r x μ E c s δ ε : ℝ}

lemma scaled_price (hc : 0 < c) (hs : 0 < s) (hd : 0 < δ)
    (hg : 0 < γ) (hp : 0 ≤ g.p α γ x) (hr : ε < r)
    (hl : E ≤ s*n → c/2 * surfacePrice d * (δ/γ) * (n:ℝ)^power d ≤ E + n/(r-ε) * g.p α γ x) :
    min s (c/2 * surfacePrice d * δ) * surfaceScale d γ n ≤ E + n/(r-ε) * g.p α γ x := by
  have hq := price_positive d
  have ha := sub_pos.mpr hr
  by_cases hh : E ≤ s*n
  · refine le_trans ?_ (hl hh)
    calc _ ≤ (c/2 * surfacePrice d * δ) * ((n:ℝ)^power d / γ) :=
          mul_le_mul (min_le_right _ _) (min_le_right _ _)
            (by positivity) (by positivity)
      _ = _ := by ring
  · refine le_trans (mul_le_mul (min_le_left s _) (min_le_left (n:ℝ) _)
      (by unfold surfaceScale; positivity) hs.le) ?_
    exact (le_of_not_ge hh).trans (le_add_of_nonneg_right (by positivity))

theorem joint_of_split (data : SelfBoundData g α μ r) (split : Splitting g α μ r) :
    Joint g α μ r := by
  intro ε he hr
  obtain ⟨c,hc,H⟩ := split
  obtain ⟨η,hη,δ₀,hδ₀,L₀,hL₀,G⟩ := dense_glue data (half_pos hc)
  let θ := min η ε
  have hθ : 0 < θ := lt_min hη he
  obtain ⟨δ,hδ,hδ',τ,hτ,s,hs,b,hb,γ₀,hγ₀,F⟩ := H θ hθ δ₀ hδ₀
  have hq := price_positive d
  refine ⟨min τ 1,lt_min hτ one_pos,min s (c/2 * surfacePrice d * δ),
    lt_min hs (by positivity), b,hb,min γ₀ (δ / max L₀ 1),
    lt_min hγ₀ (by positivity),?_⟩
  intro γ hg hγ x hx n hn
  obtain ⟨hγ,hγ'⟩ := le_min_iff.mp hγ
  obtain ⟨hx,hx'⟩ := le_min_iff.mp hx
  have h0 : 0 < n := by
    by_contra! hn'
    rw [Nat.eq_zero_of_le_zero hn',Nat.cast_zero,mul_zero] at hn
    exact hb.not_ge hn
  have hh : max L₀ 1 ≤ δ / γ := (le_div_iff₀' hg).mpr
    ((le_div_iff₀ (by positivity)).mp hγ')
  obtain ⟨hL,h1⟩ := max_le_iff.mp hh
  have h2 : γ * (δ/γ) ≤ δ₀ := by rwa [mul_div_cancel₀ _ hg.ne']
  have hp : 0 ≤ g.p α γ x := (ground_pressure_limit g data.temp α hg).nonneg x
  obtain ⟨_,hv⟩ := g.finite_potential α hg
  apply le_of_forall_pos_le_add
  intro ζ hζ
  obtain ⟨L,hL',ψ,hψ,he'⟩ :=
    cube_core (strict_trials g) (bounded_approximation g hv) n (ζ/2) (half_pos hζ)
  change g.energy (g.potential α γ) ψ < g.E α γ n + ζ/2 at he'
  have ht : min s (c/2 * surfacePrice d * δ) * surfaceScale d γ n ≤
      (g.energy (g.potential α γ) ψ - x*n + ζ/2) + n/(r-ε) * g.p α γ x := by
    refine scaled_price hc hs hδ hg hp hr fun hu => ?_
    obtain ⟨P,hP⟩ := F γ hg hγ x hx n hn L hL' ψ hψ (by linarith) _ (half_pos hζ)
    exact cut_bound hP h1 h0 hθ (min_le_right _ _) hr hc hp fun hm =>
      G γ _ hg hL h2 x hx' _ (fun _ => n) P.wave (fun _ => univ) P.law P.domain P.wall
        P.unit hm (cut_dense_mono hP (by positivity) hθ (min_le_left _ _)) hP.boundary
  linarith

/-- The sole comparison required here is the splitting of an arbitrary
finite wave. The local compactness input is used only for attainment. -/
theorem ground_of_split (g : Gas d) (rellich : Published.Rellich)
    (split : ∀ α μ r, SelfBoundData g α μ r → Splitting g α μ r) :
    SelfBinding g ∧ Drop g := by
  have hj := fun α μ r (data : SelfBoundData g α μ r) =>
    joint_of_split data (split α μ r data)
  have binding : SelfBinding g := fun α μ r data => binding_at data (hj α μ r data)
  refine ⟨binding,drop_of_estimates binding (fun α _ _ hγ => subadditive_energy g α hγ) ?_ ?_
    (fun α _ _ _ => spectral_binding g α rellich)⟩
  · exact fun α μ r data => lower_of_large binding data
      (large_of_tail data (tail data (hj α μ r data)))
  · exact fun α μ r data => good_of_bulk data
      (bulk_of_cut binding data (GridCut.cube_cut g data.strength data.repulsive))

end QuantumVDW.Glue
