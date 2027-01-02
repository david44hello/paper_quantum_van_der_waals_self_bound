module

public import QuantumVDW.LocalMean

/-!
# A uniform reference estimate with no error per empty cell
## version 0.10 — 20261226. First choose a transition slope and then take the cell large. The same estimate holds at every site, for all particle numbers and all normalized trials.
-/

@[expose] public section
open Set MeasureTheory Filter Topology
noncomputable section
namespace QuantumVDW.Corridor
open Slice GridCut Kac
variable {d n : ℕ} {g : Gas d} {α μ r c h R s B ε : ℝ}

lemma slow_choice (g : Gas d) (B : ℝ) (he : 0 < ε) :
    ∃ s > 0, g.K * slopeCost d (B*s) ≤ ε := by
  have ht : Tendsto (fun t : ℝ => g.K * slopeCost d (B*t)) (𝓝[>] 0) (𝓝 0) := by
    have hx : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa [slopeCost] using ((((hx.const_mul B).pow 2).const_mul 2).const_mul (d:ℝ)).const_mul g.K
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨s,hs,h⟩ := (hpos.and (ht.eventually (gt_mem_nhds he))).exists
  exact ⟨s,hs,le_of_lt h⟩

lemma single_strip (hd : 2 ≤ d) (hR : 0 ≤ R) (hh : R+5 ≤ h) (b : Site d) :
    StripBound (box h b) R (cellPrice d R * h^(d-1)) := by
  have hn : (region h {b})ᶜ.Nonempty := by
    rw [show region h {b} = box h b by simp [region]]
    let j : Fin d := ⟨0,by omega⟩
    exact ⟨fun i => h*b i-1,fun hx => by have := (hx j (mem_univ _)).1; linarith⟩
  have ht := strip_packing hR hh hn
  have he : region h {b} = box h b := by simp [region]
  rw [he] at ht
  intro n x hx
  refine (ht n x hx).trans (mul_le_of_le_one_left ?_ ?_)
  · have hp : 0 < h := by linarith
    unfold cellPrice facePrice
    positivity
  · have hb : boundaryCells {b} ⊆ ({b} : Finset (Site d)) := by
      classical
      exact Finset.filter_subset _ _
    exact_mod_cast (Finset.card_le_card hb).trans (Finset.card_singleton b).le

theorem cell_reference (data : SelfBoundData g α μ r) :
    ∃ c > 0, ∀ ε > 0, ∃ L > 0, ∀ h : ℝ, L ≤ h → ∀ (b : Site d) (n : ℕ)
      (ψ : Sector g n) (U : Set (Pt d)), g.normalized U ψ →
        cellExcess g h c α μ r ψ b ≤ ε * population ψ h b := by
  obtain ⟨c,hc,hμ,hd⟩ := cell_floor data
  refine ⟨c,hc,?_⟩
  intro ε he
  obtain ⟨B,hB⟩ := profile_bound
  obtain ⟨s,hs,h1⟩ := slow_choice g B (half_pos he)
  let R := g.r + 1/s
  have hr := zero_le_one.trans g.short.one_le
  have hR : 0 ≤ R := by unfold R; positivity
  let A := (α+2*c) * cellPrice d R
  refine ⟨max (R+5) (A/(ε/2)),lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  intro h hh b n ψ U hp
  obtain ⟨h2,h3⟩ := max_le_iff.mp hh
  have h0 : 0 < h := by linarith
  have hh' : g.r < h := by unfold R at h2; linarith [one_div_pos.mpr hs]
  have hf := slow_fits hB hs hr (measurable_box h b) (single_strip g.dim hR h2 b)
  refine (masked_cell data hc hμ hd hh' b hf hp).trans
    (mul_le_mul_of_nonneg_right ?_ (Glue.pop_range h0 hp b).1)
  change (α+2*c) * (cellPrice d R * h^(d-1) / h^d) + g.K * slopeCost d (B*s) ≤ ε
  have h4 : A / h ≤ ε/2 := (div_le_iff₀' h0).mpr ((div_le_iff₀ (half_pos he)).mp h3)
  have hid : (α+2*c) * (cellPrice d R * h^(d-1) / h^d) = A/h := by
    have hpow : h^d = h^(d-1)*h := by
      rw [← pow_succ, Nat.sub_add_cancel (by have := g.dim; omega : 1 ≤ d)]
    rw [hpow]
    unfold A
    field_simp
  rw [hid]
  linarith

end QuantumVDW.Corridor
