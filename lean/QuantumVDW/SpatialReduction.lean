module

public import QuantumVDW.SpatialCut

/-!
# Finite spatial selection implies the two ground-state theorems
## version 0.10 — 20261226. The only remaining construction on this route is the smooth field and spatial cut with the stated occupation estimates.
-/

@[expose] public section
open Set Filter Topology
noncomputable section
namespace QuantumVDW.Walls.Field
open Corridor Glue
variable {d n : ℕ} {g : Gas d} {α γ h μ r c A ε η ζ θ κ K q : ℝ}
  {I : Type} [Fintype I] [DecidableEq I] {U : Set (Pt d)} {ψ : Sector g n}

def Admits (M : Field d n I) (hp : g.normalized U ψ)
    (R : ℕ) (α γ h r c ε η A θ κ : ℝ) : Prop :=
  (∃ B ≥ 0, ∃ C ≥ 0, B*C ≤ κ * h^d ∧ ∀ x, separated x → budget M.value B C x) ∧
  ∀ j, M.hiddenAt hp R j ≤ θ * M.areaAt hp R 0 →
    ∃ Q, M.Adequate hp R j α γ h r c ε η A Q

def Spatial (g : Gas d) (α μ r : ℝ) : Prop :=
  ∀ c > 0, ∃ A > 0, ∀ η > 0, ∃ ε > 0, ∀ δ₀ > 0, ∃ δ > 0, δ ≤ δ₀ ∧
    ∃ R : ℕ, ∃ θ > 0, ∀ κ > 0, ∃ τ > 0, ∃ s > 0, ∃ b > 0, ∃ γ₀ > 0,
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ x : ℝ, |x-μ| ≤ τ →
      ∀ n : ℕ, b ≤ γ^d*n → ∀ L : ℝ, 0 < L → ∀ φ : Sector g n,
      ∀ hp : g.normalized (QuantumVDW.cube d L) φ, g.energy (g.potential α γ) φ - x*n ≤ s*n →
      ∃ (t : ℕ) (M : Field d n (Fin t)), M.Admits hp R α γ (δ/γ) r c ε η A θ κ

lemma controlled_mono {M : Field d n I} {hp : g.normalized U ψ} {R j : ℕ} {E E' : ℝ}
    (hc : M.Controlled hp R j E) (hle : E ≤ E') : M.Controlled hp R j E' := by
  intro Z _ _ F hf
  obtain ⟨P,hP,he⟩ := hc Z F hf
  exact ⟨P,hP,fun v hv => (he v hv).trans (add_le_add le_rfl hle)⟩

lemma pay_cost (g : Gas d) (ha : 0 < A) (hq : 0 < q) (hK : 0 ≤ K) (hh : 0 < h)
    {B C X W : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hbc : B*C ≤ A*q/(g.K*(K+1)) * h^d)
    (hx : X ≤ W) (hw : 0 ≤ W) (hz : 0 < ζ) :
    g.K * (B*C*K) * ((X + ζ/(A*h^d))/q) ≤ A * h^d * W + ζ := by
  have hk := g.kinetic_pos
  have hs : g.K * (B*C*K) ≤ A*h^d*q := by
    have h1 := mul_le_mul_of_nonneg_right hbc (show 0 ≤ g.K*(K+1) by positivity)
    rw [mul_right_comm _ (h^d),div_mul_cancel₀ _ (by positivity)] at h1
    linarith [show 0 ≤ g.K*(B*C) by positivity]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add hx le_rfl) hq.le) (by positivity : 0 ≤ g.K*(B*C*K))).trans ?_
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq ?_
  field_simp

theorem selection_of_spatial (H : Spatial g α μ r) : Selection g α μ r := by
  intro c hc
  obtain ⟨A,hA,H⟩ := H c hc
  refine ⟨A,hA,?_⟩
  intro η hη
  obtain ⟨ε,he,H⟩ := H η hη
  refine ⟨ε,he,?_⟩
  intro δ₀ hδ₀
  obtain ⟨δ,hδ,hδ',R,θ,hθ,H⟩ := H δ₀ hδ₀
  obtain ⟨K,hK,hs⟩ := scale_measurement
  obtain ⟨q,hq,hs⟩ := hs d R θ hθ
  have hk := g.kinetic_pos
  obtain ⟨τ,hτ,s,hsg,b,hb,γ₀,hγ₀,G⟩ := H (A*q/(g.K*(K+1))) (by positivity)
  refine ⟨δ,hδ,hδ',τ,hτ,s,hsg,b,hb,γ₀,hγ₀,?_⟩
  intro γ hg hγ x hx n hn L hL φ hp hE ζ hz
  obtain ⟨t,M,⟨B,hB,C,hC,hbc,hder⟩,hcut⟩ := G γ hg hγ x hx n hn L hL φ hp hE
  obtain ⟨j,hj,hctrl⟩ := hs n (Fin t) M g _ φ hp B C (ζ/(A*(δ/γ)^d))
    hB hC (by positivity) hder
  obtain ⟨Q,hQ⟩ := hcut j hj
  have hw := wall_nonneg hQ.exposed
  have hcost := pay_cost g hA hq hK (div_pos hδ hg) hB hC hbc hQ.size hw hz
  exact pieces hp hg hQ (controlled_mono hctrl hcost) hz

theorem ground_of_spatial (g : Gas d) (rellich : Published.Rellich)
    (H : ∀ α μ r, SelfBoundData g α μ r → Spatial g α μ r) :
    SelfBinding g ∧ Drop g :=
  ground_of_selection g rellich fun α μ r data => selection_of_spatial (H α μ r data)

end QuantumVDW.Walls.Field
