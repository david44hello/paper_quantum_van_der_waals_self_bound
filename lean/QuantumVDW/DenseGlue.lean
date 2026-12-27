module

public import QuantumVDW.CorrectedGlue
public import QuantumVDW.Results

/-!
# Gluing dense pieces at zero temperature
## version 0.10 — 20261226. For each prescribed wall price the error is made smaller, uniformly in particle number and in the volume occupied by the pieces.
-/

@[expose] public section
open Set MeasureTheory Filter Topology
noncomputable section
namespace QuantumVDW.Glue
open Kac Corridor
variable {d n m : ℕ} {g : Gas d} {α γ h μ r ε : ℝ}
  {Ω : Type} [Fintype Ω] {N : Ω → ℕ}

def reach (γ h : ℝ) := ⌈1/(γ*h)⌉₊

lemma reach_ge (hg : 0 < γ) (hh : 0 < h) : 1 ≤ γ*h*reach γ h :=
  (div_le_iff₀' (mul_pos hg hh)).mp (Nat.le_ceil _)

lemma correction_eq (hg : 0 < γ) (hh : 0 < h) (hm : 1 ≤ γ*h*m)
    (ψ : ∀ i, Sector g (N i)) (w : Law Ω) (D : Ω → Finset (Site d)) (α r : ℝ) :
    correction g α γ h r m ψ w D = correction g α γ h r (reach γ h) ψ w D := by
  have hle : reach γ h ≤ m := Nat.ceil_le.mpr ((div_le_iff₀' (mul_pos hg hh)).mpr hm)
  unfold correction
  congr 1
  symm
  refine Finset.sum_subset (fun k hk => mem_radius.mpr fun j =>
    (mem_radius.mp hk j).trans (by exact_mod_cast hle)) ?_
  intro k _ hk
  rw [linkFactor_zero g α hh hg (reach_ge hg hh) hk,repair,zero_mul]

lemma error_choice (g : Gas d) (α r : ℝ) (he : 0 < ε) :
    ∃ η > 0, ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      smallError g α δ r η ≤ ε := by
  have hi : Tendsto (fun x : ℝ => α * (x^2 + 2*cap d r*x)) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id
    simpa using ((hid.pow 2).add (hid.const_mul (2*cap d r))).const_mul α
  have hpos : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨η,hη,hη'⟩ := (hpos.and (hi.eventually (gt_mem_nhds he))).exists
  have hl : Tendsto (fun δ => smallError g α δ r η) (𝓝[>] (0:ℝ))
      (𝓝 (α*(η^2+2*cap d r*η))) := by
    simpa [smallError] using (((oscillation_limit g).mul_const ((cap d r)^2)).const_add
      (η^2+2*cap d r*η)).const_mul α
  obtain ⟨δ,hδ,ha⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hl.eventually (gt_mem_nhds hη'))
  exact ⟨η,hη,δ,hδ,fun x hx hx' => le_of_lt (ha ⟨hx,hx'⟩)⟩

/-- Payoff of the piece, including the tangent terms for interactions with the omitted cells. -/
def corrected (g : Gas d) (α γ h μ r : ℝ) (ψ : ∀ i, Sector g (N i))
    (w : Law Ω) (D : Ω → Finset (Site d)) :=
  seed g α γ h μ ψ w D + correction g α γ h r (reach γ h) ψ w D

theorem dense_glue (data : SelfBoundData g α μ r) (he : 0 < ε) :
    ∃ η > 0, ∃ δ₀ > 0, ∃ L > 0, ∀ γ h : ℝ, 0 < γ → L ≤ h → γ*h ≤ δ₀ →
      ∀ x : ℝ, |x-μ| ≤ 1 →
      ∀ (Ω : Type) [Fintype Ω] (N : Ω → ℕ) (ψ : ∀ i, Sector g (N i)) (U : Ω → Set (Pt d))
        (w : Law Ω) (D : Ω → Finset (Site d)) (W : ℝ),
      (∀ i, g.normalized (U i) (ψ i)) → 0 < mass w D → Dense g r h η ψ w D →
      WallBound g α γ h w D W →
      corrected g α γ h x r ψ w D ≤ mass w D * h^d * g.p α γ x + ε * h^d * W := by
  have ha := data.strength
  obtain ⟨η,hη,δ,hδ,hd⟩ := error_choice g α r he
  obtain ⟨C,hC,hg⟩ := averaged_glue g (show 0 < α+|μ|+1 by positivity)
  have hr := g.short.one_le
  refine ⟨η,hη,min δ 1,lt_min hδ one_pos,max (g.r+5) (2*C/ε),
    lt_of_lt_of_le (by linarith) (le_max_left _ _),?_⟩
  intro γ h hγ hh hδ' x hx Ω _ N ψ U w D W hp hm hz hw
  obtain ⟨hh1,hh2⟩ := max_le_iff.mp hh
  obtain ⟨hd1,hd2⟩ := le_min_iff.mp hδ'
  have h0 : 0 < h := by linarith
  have hx' : |x| ≤ α+|μ|+1 := by linarith [abs_sub_abs_le_abs_sub x μ]
  obtain ⟨m,_,hmg,ht,H⟩ := hg α x ha (by linarith [abs_nonneg μ]) hx' γ h hγ hh1 hd2
    (ground_pressure_limit g data.temp α hγ)
  have hs := repaired_seed data.repulsive ha hγ (by linarith) hd2 hη hp hm hz hw x ht
  rw [correction_eq hγ h0 hmg] at hs
  have hu := H Ω N ψ U w D hp hm
  have hd' := hd _ (mul_pos hγ h0) hd1
  have hw' := wall_nonneg hw
  have h3 := mul_le_mul_of_nonneg_right hd' (show 0 ≤ h^d * W by positivity)
  have h4 := mul_le_mul_of_nonneg_left hw.boundary (show 0 ≤ C*h^(d-1) by positivity)
  have h5 := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hh2)
    (show 0 ≤ h^(d-1) * W by positivity)
  rw [show h*ε*(h^(d-1)*W) = ε*h^d*W by
    rw [show h^d = h^(d-1)*h by rw [← pow_succ,Nat.sub_add_cancel (by have := g.dim; omega : 1 ≤ d)]]
    ring] at h5
  unfold corrected
  linarith

end QuantumVDW.Glue
