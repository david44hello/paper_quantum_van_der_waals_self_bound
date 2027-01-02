module

public import QuantumVDW.SamplerLimit

/-!
# A sufficient finite occupation problem
## version 0.10 — 20261226. The energy hypothesis is discharged using the unmeasured payment estimate. Uniform derivative budgets follow from bounds on the rows and columns of the matrix of local averages.
-/

@[expose] public section
open Set
noncomputable section
namespace QuantumVDW.Walls
open Kac Corridor

variable {d n : ℕ} {g : Gas d} {α μ r h γ B : ℝ}

/-- The trial law is the original position distribution. Its total payment
is small in every finite grid containing the trial. No regularity of the density
of that distribution enters this property. -/
def Small (g : Gas d) (α γ h r c ξ : ℝ) (ψ : Sector g n) (L : ℝ) : Prop :=
  ∀ T : Finset (Site d), QuantumVDW.cube d L ⊆ region h T →
    Corridor.discard g α γ h r c ψ T ≤ ξ*n

structure Matrix (d : ℕ) (A : ℝ) where
  sensors : ℕ
  cells : ℕ
  loc : Fin sensors → Site d
  injective : Function.Injective loc
  source : Fin cells → Site d
  inj : Function.Injective source
  coeff : Fin sensors → Fin cells → ℝ
  offset : Fin sensors → ℝ
  row : ∀ i, ∑ j, |coeff i j| ≤ A
  col : ∀ j, ∑ i, |coeff i j| ≤ A

def Matrix.field {A : ℝ} (P : Matrix d A) (hB : ProfileBound B) (h : ℝ) (n : ℕ) :=
  sampler (n := n) hB h P.source (weights d h P.coeff) P.offset P.loc P.injective

/-- Outstanding spatial step. Given a low-payment trial, find the local averages
and the layer defining the cut. Every statistic in Adequate is tested in that
original trial with the actual conditional probabilities of the compact labels. -/
def OccupationProblem (g : Gas d) (α r : ℝ) : Prop :=
  ∀ B : ℝ, ∀ hB : ProfileBound B, ∀ c₀ > 0, ∀ c > 0, ∃ A > 0,
    ∀ η > 0, ∃ ε > 0, ∃ ξ > 0, ∀ δ₀ > 0, ∃ δ > 0, δ ≤ δ₀ ∧
    ∃ R : ℕ, ∃ θ > 0, ∃ M > 0, ∃ b > 0, ∃ H > 0,
    ∀ γ h : ℝ, 0 < γ → H ≤ h → γ*h = δ →
    ∀ n : ℕ, b ≤ γ^d*n → ∀ L : ℝ, 0 < L → ∀ ψ : Sector g n,
    ∀ hp : g.normalized (QuantumVDW.cube d L) ψ, Small g α γ h r c₀ ξ ψ L →
    ∃ P : Matrix d M, ∀ j, (P.field hB h n).hiddenAt hp R j ≤
        θ * (P.field hB h n).areaAt hp R 0 →
      ∃ Q, (P.field hB h n).Adequate hp R j α γ h r c ε η A Q

theorem spatial_of_occupation (data : SelfBoundData g α μ r) (H : OccupationProblem g α r) :
    Field.Spatial g α μ r := by
  obtain ⟨B,hB⟩ := profile_bound
  obtain ⟨c₀,hc₀,hlow⟩ := low_payment data
  intro c hc
  obtain ⟨A,hA,H⟩ := H B hB c₀ hc₀ c hc
  refine ⟨A,hA,?_⟩
  intro η hη
  obtain ⟨ε,he,ξ,hξ,H⟩ := H η hη
  refine ⟨ε,he,?_⟩
  intro δ₀ hδ₀
  have ht : 0 < ξ/4 := by positivity
  obtain ⟨L₁,hL₁,δ₁,hδ₁,hz⟩ := hlow (ξ/4) ht
  obtain ⟨δ,hδ,hδ',R,θ,hθ,M,hM,b,hb,L₂,hL₂,hmat⟩ := H _ (lt_min hδ₀ hδ₁)
  refine ⟨δ,hδ,(le_min_iff.mp hδ').1,R,θ,hθ,?_⟩
  intro κ hκ
  obtain ⟨L₃,hL₃,hbgt⟩ := sampler_budget_small g.dim hB hM.le hκ
  let L₀ := max L₁ (max L₂ L₃)
  have hl : 0 < L₀ := hL₁.trans_le (le_max_left _ _)
  refine ⟨ξ/4,ht,ξ/4,ht,b,hb,δ/L₀,by positivity,?_⟩
  intro γ hg hγ x hx n hn L hL ψ hp hE
  let h := δ/γ
  have hh : L₀ ≤ h := (le_div_iff₀' hg).mpr ((le_div_iff₀ hl).mp hγ)
  obtain ⟨hh1,hh23⟩ := max_le_iff.mp hh
  obtain ⟨hh2,hh3⟩ := max_le_iff.mp hh23
  have heq : γ*h = δ := mul_div_cancel₀ _ hg.ne'
  have hd : γ*h ≤ δ₁ := heq.le.trans (le_min_iff.mp hδ').2
  have hs : Small g α γ h r c₀ ξ ψ L := by
    intro T hT
    have hu := hz γ h hg hh1 hd x hx T n ψ (normalized_mono hp hT) hE
    linarith
  obtain ⟨P,hQ⟩ := hmat γ h hg hh2 heq n hn L hL ψ hp hs
  refine ⟨P.sensors,P.field hB h n,?_,hQ⟩
  exact hbgt h hh3 n _ _ P.source P.inj P.coeff P.offset P.col P.row

theorem ground_of_occupation (g : Gas d) (hrel : Published.Rellich)
    (H : ∀ α μ r, SelfBoundData g α μ r → OccupationProblem g α r) :
    SelfBinding g ∧ Drop g :=
  Field.ground_of_spatial g hrel fun α μ r data => spatial_of_occupation data (H α μ r data)

end QuantumVDW.Walls

namespace QuantumVDW
variable {d : ℕ}

/-- Joint reduction. Both remaining arguments in the last two hypotheses
belong to this paper. They are not included among the outside inputs. -/
theorem occupation_targets (g : Gas d)
    (thermal : Published.ThermalLimit g) (ref : Published.ThermalReference g)
    (ssa : Published.FockEntropy g) (rellich : Published.Rellich)
    (phases : PhaseComparisons g)
    (occupations : ∀ α μ r, SelfBoundData g α μ r → Walls.OccupationProblem g α r) :
    DensityJump g ∧ (TypicalStrengths g.reference (closePacking d) ∧ UniformRange g.reference g.p) ∧
    SelfBinding g ∧ Drop g :=
  spatial_targets g thermal ref ssa rellich phases
    (fun α μ r data => Walls.spatial_of_occupation data (occupations α μ r data))

end QuantumVDW
