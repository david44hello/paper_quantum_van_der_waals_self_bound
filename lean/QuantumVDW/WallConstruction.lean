module

public import QuantumVDW.MeanSplit

/-!
# Ground-state reduction to wall selection and measurement
## version 0.10 — 20261226. The cut construction must control the density, the charge of the visible walls and the localization cost. It contains no spectral, pressure, gluing or surface estimate.
-/

@[expose] public section
open Set Filter Topology
noncomputable section
namespace QuantumVDW.Corridor
open Glue

variable {d n : ℕ} {g : Gas d} {α γ h μ r x c ε η A ζ : ℝ}

def PieceOutside {h : ℝ} (P : Piece g n) (T : Fin P.count → Finset (Site d)) : Prop :=
  (∀ i, g.normalized (region h (P.domain i ∪ T i)) (P.wave i)) ∧
  ∀ i, Disjoint (P.domain i) (T i)

def income (P : Piece g n) (T : Fin P.count → Finset (Site d)) (α γ h r c ε : ℝ) :=
  P.law.mean fun i => netPayment g α γ h r c ε (P.wave i) (P.domain i) (T i)

def measured (P : Piece g n) (α γ : ℝ) :=
  P.law.mean fun i => g.energy (g.potential α γ) (P.wave i)

structure Selected (P : Piece g n) (T : Fin P.count → Finset (Site d))
    (α γ h r c ε η A ζ : ℝ) (φ : Sector g n) : Prop where
  support : PieceOutside (h := h) P T
  many : (n:ℝ)/2 ≤ retained P.wave h P.law P.domain
  dense : Dense g r h η P.wave P.law P.domain
  wall : WallBound g α γ h P.law P.domain P.wall
  payment : 2*A*h^d*P.wall - ζ ≤ income P T α γ h r c ε
  cost : measured P α γ ≤ g.energy (g.potential α γ) φ + A*h^d*P.wall + ζ

def Selection (g : Gas d) (α μ r : ℝ) : Prop :=
  ∀ c > 0, ∃ A > 0, ∀ η > 0, ∃ ε > 0, ∀ δ₀ > 0, ∃ δ > 0, δ ≤ δ₀ ∧
    ∃ τ > 0, ∃ s > 0, ∃ b > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ x : ℝ, |x-μ| ≤ τ → ∀ n : ℕ, b ≤ γ^d*n →
    ∀ L : ℝ, 0 < L → ∀ φ : Sector g n, g.normalized (cube d L) φ →
      g.energy (g.potential α γ) φ - x*n ≤ s*n → ∀ ζ > 0,
      ∃ (P : Piece g n) (T : Fin P.count → Finset (Site d)),
        Selected P T α γ (δ/γ) r c ε η A ζ φ

lemma cut_of_selected (data : SelfBoundData g α μ r) (hg : 0 < γ) (hh : 0 < h) (h1 : γ*h ≤ 1)
    {P : Piece g n} {T : Fin P.count → Finset (Site d)} {φ : Sector g n}
    (hf : Selected P T α γ h r c ε η A ζ φ)
    (hl : ∀ i, ∀ b ∈ T i, cellExcess g h c α μ r (P.wave i) b ≤ ε * population (P.wave i) h b)
    (he : ε+(x-μ)+outerError g α γ h ≤ 3*ε) :
    Cut P α γ h x r η A (g.energy (g.potential α γ) φ - x*n + 2*ζ) := by
  refine ⟨hf.many,hf.dense,hf.wall,?_⟩
  have ht := mean_split data hg hh h1 P.law hf.support.1 hf.support.2 hl he
  change -P.price α γ h x r + income P T α γ h r c ε ≤ measured P α γ - x*n at ht
  linarith [hf.payment,hf.cost]

theorem split_of_selection (data : SelfBoundData g α μ r) (H : Selection g α μ r) :
    Splitting g α μ r := by
  obtain ⟨c,hc,hf⟩ := cell_reference data
  obtain ⟨A,hA,ha⟩ := H c hc
  refine ⟨A,hA,?_⟩
  intro η hη δ₀ hδ₀
  obtain ⟨ε,he,hsel⟩ := ha η hη
  obtain ⟨δ₁,hδ₁,hd⟩ := choose_scales data he
  obtain ⟨L₀,hL₀,hl⟩ := hf ε he
  obtain ⟨δ,hδ,hδ',τ,hτ,s,hs,b,hb,γ₀,hγ₀,G⟩ := hsel _ (lt_min hδ₀ hδ₁)
  obtain ⟨hδ0,hδ1⟩ := le_min_iff.mp hδ'
  refine ⟨δ,hδ,hδ0,min τ ε,lt_min hτ he,s,hs,b,hb,min γ₀ (δ/max L₀ 1),
    lt_min hγ₀ (by positivity),?_⟩
  intro γ hg hγ x hx n hn L hL ψ hp hE ζ hζ
  obtain ⟨hγ,hγ'⟩ := le_min_iff.mp hγ
  obtain ⟨ht,hx'⟩ := le_min_iff.mp hx
  have hh : max L₀ 1 ≤ δ / γ := (le_div_iff₀' hg).mpr
    ((le_div_iff₀ (by positivity)).mp hγ')
  obtain ⟨hL',h1⟩ := max_le_iff.mp hh
  obtain ⟨he',h2⟩ := hd γ (δ/γ) hg h1 (by rwa [mul_div_cancel₀ _ hg.ne']) x hx'
  obtain ⟨P,T,hP⟩ := G γ hg hγ x ht n hn L hL ψ hp hE _ (half_pos hζ)
  have Hcut := cut_of_selected data hg (by positivity) h2 hP
    (fun i b _ => hl _ hL' b _ _ _ (P.unit i)) he'
  rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] at Hcut
  exact ⟨P,Hcut⟩

theorem ground_of_selection (g : Gas d) (rellich : Published.Rellich)
    (H : ∀ α μ r, SelfBoundData g α μ r → Selection g α μ r) :
    SelfBinding g ∧ Drop g :=
  ground_of_split g rellich fun α μ r h => split_of_selection h (H α μ r h)

end QuantumVDW.Corridor
