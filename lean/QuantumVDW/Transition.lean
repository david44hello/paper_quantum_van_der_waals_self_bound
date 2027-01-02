module

public import QuantumVDW.GapJump
public import QuantumVDW.Endpoints

/-! # From convergence and a gap to Theorems 1.1 and 1.2

The gap is imposed only at differentiability points. All perturbation
parameters are uniform on a neighborhood of the reference strength.
-/

@[expose] public section

open Set Filter Topology
namespace QuantumVDW

/-- Local uniform version of Lemma 2.2(c). -/
def LocalApproximation (a : ℝ → EReal) (p : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ α > 0, ∀ μ : ℝ, ∀ δ > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ β : ℝ, 0 < β → |β - α| ≤ 1 → ∀ x : ℝ, |x - μ| ≤ 1 → |p β γ x - pv a β x| ≤ δ

/-- Proposition 6.1. -/
def ForbiddenSlopes (a : ℝ → EReal) (p : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ α > 0, ∀ μ l r, NondegKink a α μ l r →
    ∀ ε > 0, ∃ τ > 0, ∃ s > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ β : ℝ, |β - α| ≤ s → ∀ x : ℝ, |x - μ| ≤ τ →
        ∀ m : ℝ, HasDerivAt (p β γ) m x → m ∉ Icc (l + ε) (r - ε)

variable {a : ℝ → EReal} {R : ℝ} {p : ℝ → ℝ → ℝ → ℝ}

/-- The deduction of Proposition 6.2 from the approximation and Proposition 6.1. -/
theorem localJump_of_gap (had : Admissible a R)
    (conv : ∀ α > 0, ∀ γ > 0, ConvexOn ℝ univ (p α γ))
    (approximation : LocalApproximation a p) (gap : ForbiddenSlopes a p) :
    LocalJump a p := by
  intro α hα μ l r hk ε hε
  obtain ⟨-, hlt, -, -⟩ := scalarBasic _ _ had _ _ _ _ hk.toKinkWith
  let e := min ε ((r - l) / 4)
  have he : 0 < e := lt_min hε (by linarith)
  have heε : e ≤ ε := min_le_left _ _
  have hed : e ≤ (r - l) / 4 := min_le_right _ _
  obtain ⟨τ, hτ, s, hs, γ₀, hγ₀, hgap⟩ := gap α hα μ l r hk e he
  obtain ⟨t₀, ht₀, hep⟩ := Endpoints.endpoint_slopes had hk e he
  let t := min (min τ t₀) (min ε (1/2))
  have ht : 0 < t := by unfold t; positivity
  have ha : t ≤ τ := (min_le_left _ _).trans (min_le_left _ _)
  have hb : t ≤ t₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hc : t ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hd : t ≤ 1/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨s', hs', δ, hδ, hsl⟩ := hep t ht hb
  obtain ⟨γ₁, hγ₁, happ⟩ := approximation α hα μ δ hδ
  refine ⟨min (min s s') (min 1 (α/2)), by positivity, min γ₀ γ₁, lt_min hγ₀ hγ₁,
    fun γ hγ hγ' β hβ => ?_⟩
  simp only [le_min_iff] at hβ hγ'
  have hbpos : 0 < β := by linarith [(abs_le.mp hβ.2.2).1]
  have hp := conv β hbpos γ hγ
  obtain ⟨hm1, hm2, hp1, hp2⟩ := hsl β hβ.1.2 _ hp
    (fun x hx => happ γ hγ hγ'.2 β hbpos hβ.2.1 x (by linarith))
  obtain ⟨z, hz, hl, hr, hj⟩ := Pressure.gap_jump hp (a := μ - t) (b := μ + t)
    (x := l+e) (y := r-e) (by linarith) (by linarith)
    ((Pressure.lr hp _).trans hm2) (hp1.trans (Pressure.lr hp _))
    (fun x hx => hgap γ hγ hγ'.1 β hβ.1.1 x
      (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩))
  refine ⟨z, _, _, abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩, hj, ?_, ?_⟩
  · have h1 := hm1.trans (Pressure.monoL hp hz.1)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have h2 := (Pressure.monoR hp hz.2).trans hp2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The analytical reduction of the first two theorems. The quantitative
approximation and forbidden slopes are separate proof obligations. -/
theorem transition_of_gap {d : ℕ} (g : Gas d) (had : Admissible g.reference (closePacking d))
    (hc : ∀ α > 0, ∀ γ > 0, ConvexOn ℝ univ (g.p α γ))
    (ha : LocalApproximation g.reference g.p) (hg : ForbiddenSlopes g.reference g.p) :
    DensityJump g ∧ TypicalStrengths g.reference (closePacking d) ∧ UniformRange g.reference g.p := by
  have hj := localJump_of_gap had hc ha hg
  exact ⟨densityJump_of_local g hc hj, typical_strengths had, uniform_of_local had hj⟩

end QuantumVDW
