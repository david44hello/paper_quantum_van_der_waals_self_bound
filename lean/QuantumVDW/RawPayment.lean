module

public import QuantumVDW.SpatialTargets

/-!
# Total payment in the unmeasured position law
## version 0.10 — 20261226. Use the splitting bound with an empty retained set, before assigning any labels. The estimate is uniform in the surrounding board.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Corridor
open Glue GridCut Kac Slice

variable {d n t : ℕ} {g : Gas d} {ψ : Sector g n} {D T : Finset (Site d)}
  {α γ h μ x c r ε L : ℝ}

lemma inside_board (hh : 0 < h) (ht : L ≤ t*h) :
    cube d L ⊆ region h (board d t) := by
  intro y hy
  rw [mem_region hh]
  have hi (i : Fin d) : 0 ≤ idx h y i ∧ idx h y i < t := by
    obtain ⟨ha,hb⟩ := hy i (mem_univ _)
    refine ⟨Int.floor_nonneg.mpr (by positivity),?_⟩
    rw [idx,Int.floor_lt]
    push_cast
    exact (div_lt_iff₀ hh).mpr (hb.trans_le ht)
  let b := fun i : Fin d => (⟨(idx h y i).toNat,by have := hi i; omega⟩ : Fin t)
  refine Finset.mem_image.mpr ⟨b,Finset.mem_univ _,?_⟩
  funext i
  exact Int.toNat_of_nonneg (hi i).1

lemma total_pop (hh : 0 < h) (hp : g.normalized (region h T) ψ) :
    (∑ b ∈ T, population ψ h b) = n := by
  have h0 : ∀ y : Position d n, (∀ i, y i ∈ region h T) → (∑ b ∈ T, number h b y) = n := by
    intro y hy
    have hs := sum_cells hh T y (fun _ => 1)
    rw [show selected (region h T) y = Finset.univ from
      Finset.eq_univ_of_forall fun i => mem_selected.mpr (hy i)] at hs
    simpa [number,occupants] using hs.symm
  unfold population meanPotential
  rw [Finset.sum_comm]
  calc _ = ∑ σ, (n:ℝ) * ∫ y, ‖ψ.val σ y‖^2 := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          have hi b := Tensor.integrable_bm ψ (number_bm h b) σ
          rw [← integral_finsetSum _ (fun b _ => hi b),← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [hp.2.1 σ] with y hy
          by_cases hne : ψ.val σ y = 0
          · simp [hne]
          simp only [← Finset.sum_mul,h0 y (hy hne).2]
    _ = _ := by rw [← Finset.mul_sum,show (∑ σ, ∫ y, ‖ψ.val σ y‖^2) = 1 from hp.1,mul_one]

lemma empty_cut (data : SelfBoundData g α μ r) (hg : 0 < γ) (hh : 0 < h) (h1 : γ*h ≤ 1)
    (hp : g.normalized (region h T) ψ)
    (hl : ∀ b ∈ T, cellExcess g h c α μ r ψ b ≤ ε * population ψ h b)
    (he : ε+(x-μ)+outerError g α γ h ≤ 3*ε) :
    discard g α γ h r c ψ T ≤ g.energy (g.potential α γ) ψ - x*n + 3*ε*n := by
  have h0 : g.normalized (region h (∅ ∪ T)) ψ := by simpa using hp
  have hs := split_one data hg hh h1 h0 (by simp) hl he
  have hc : Core ψ := fun σ => (hp.2.1 σ).mono fun _ hx hn => (hx hn).1
  obtain ⟨_,hv⟩ := g.finite_potential α hg
  rw [sharp_eq hh hv hc,outsideNumber,total_pop hh hp] at hs
  simp only [Finset.sum_empty,flux,expose,mul_zero,Finset.sum_const_zero] at hs
  linarith

theorem low_payment (data : SelfBoundData g α μ r) :
    ∃ c > 0, ∀ ε > 0, ∃ H > 0, ∃ δ₀ > 0,
      ∀ γ h : ℝ, 0 < γ → H ≤ h → γ*h ≤ δ₀ → ∀ x : ℝ, |x-μ| ≤ ε →
      ∀ (T : Finset (Site d)) (n : ℕ) (ψ : Sector g n),
      g.normalized (region h T) ψ → g.energy (g.potential α γ) ψ - x*n ≤ ε*n →
        discard g α γ h r c ψ T ≤ 4*ε*n := by
  obtain ⟨c,hc,H⟩ := cell_reference data
  refine ⟨c,hc,?_⟩
  intro ε he
  obtain ⟨L,hL,hl⟩ := H ε he
  obtain ⟨δ,hδ,hd⟩ := choose_scales data he
  refine ⟨max L 1,lt_of_lt_of_le hL (le_max_left _ _),δ,hδ,?_⟩
  intro γ h hg hh h1 x hx T n ψ hp hE
  obtain ⟨hL,hH⟩ := max_le_iff.mp hh
  obtain ⟨ht,h2⟩ := hd γ h hg hH h1 x hx
  have hi := empty_cut data hg (zero_lt_one.trans_le hH) h2 hp
    (fun b _ => hl h hL b n ψ _ hp) ht
  linarith

end QuantumVDW.Corridor
