module

public import QuantumVDW.ChannelCost
public import QuantumVDW.SubsystemField

/-!
# Measured waves and their configuration observables
## version 0.10 — 20261226. Every regularized outcome has positive mass and a normalized wave with the original symmetry and support. The occupation law is explicit.
-/

@[expose] public section
open Set MeasureTheory Filter Topology
noncomputable section
namespace QuantumVDW.Walls.Field
open Truncate Slice Measurement Glue

variable {d n : ℕ} {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    {g : Gas d} {ψ : Sector g n} {D : Set (Pt d)} {ε L : ℝ}
    (M : Field d n I) (F : (I → Fin 2) → Z)

def raw (ψ : Sector g n) (z : Z) (f : Position d n → ℝ) :=
  meanPotential ψ fun x => partitionProb label F (M.value x) z * f x

lemma prob_bound (z : Z) : BM fun x => partitionProb label F (M.value x) z := by
  refine ⟨(contDiff_partitionProb label_smooth F z).continuous.measurable.comp
    M.regular.continuous.measurable,1,fun x => ?_⟩
  rw [abs_of_nonneg (prob_nn F _ _),← prob_total F (M.value x)]
  exact Finset.single_le_sum (fun i _ => prob_nn _ _ i) (Finset.mem_univ _)

lemma piece_mean (he : 0 < ε) (z : Z) (hw : Multiplier (channel F ε M.value z) 1 L)
    (ψ : Sector g n) {f : Position d n → ℝ} (hf : BM f) :
    meanPotential (mulSmooth ψ hw) f =
      (M.raw F ψ z f + ε * meanPotential ψ f) / denom Z ε := by
  have h1 := Tensor.integrable_bm ψ ((M.prob_bound F z).mul hf)
  have h2 := Tensor.integrable_bm ψ hf
  unfold raw meanPotential
  rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_const_mul,← integral_add (h1 σ) ((h2 σ).const_mul ε),← integral_div]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [mulSmooth,channel,Function.comp_apply,norm_sq_mul,amplitude_square F he]
  ring

lemma positive_mass (he : 0 < ε) (z : Z) (hw : Multiplier (channel F ε M.value z) 1 L)
    (hp : g.normalized D ψ) : 0 < (mulSmooth ψ hw).mass := by
  have hz : 0 ≤ M.raw F ψ z (fun _ => 1) := by
    unfold raw meanPotential
    refine Finset.sum_nonneg fun _ _ => integral_nonneg fun x => ?_
    exact mul_nonneg (mul_nonneg (prob_nn _ _ _) zero_le_one) (sq_nonneg _)
  rw [← Tensor.mean_one, M.piece_mean F he z hw ψ (BM.const 1),Tensor.mean_one,hp.1,mul_one]
  exact div_pos (add_pos_of_nonneg_of_pos hz he) (denom_pos Z he)

structure Realization (g : Gas d) (n : ℕ) (D : Set (Pt d)) (Z : Type) [Fintype Z] where
  weight : Law Z
  state : Z → Sector g n
  unit : ∀ z, g.normalized D (state z)

lemma realize (he : 0 < ε) (hp : g.normalized D ψ) :
    ∃ P : Realization g n D Z,
      (∀ v : Pt d → ℝ, (∃ R, IsShortForce v R) →
        (P.weight.mean fun z => g.energy v (P.state z)) =
          g.energy v ψ + g.K * Localization.cost (channel F ε M.value) ψ) ∧
      ∀ z, ∀ f : Position d n → ℝ, BM f →
        P.weight.weight z * meanPotential (P.state z) f =
          (M.raw F ψ z f + ε * meanPotential ψ f) / denom Z ε := by
  obtain ⟨L,hw⟩ := M.multipliers F he
  let w : Law Z := {
    weight := fun z => (mulSmooth ψ (hw z)).mass
    nonneg := fun _ => Localization.mass_nonneg _
    total := Localization.sum_probability hw (M.channel_sum F he) hp }
  let P : Realization g n D Z := {
    weight := w
    state := fun z => Localization.normalize (mulSmooth ψ (hw z))
    unit := fun z => Localization.normalized_piece hp (hw z) (M.channel_symm F ε z)
      (M.positive_mass F he z (hw z) hp) }
  refine ⟨P,?_,?_⟩
  · rintro v ⟨R,hv⟩
    have hi := Tensor.integrable_of_bounded hv.measurable hv.bounded hp
    have heq := Localization.energy_eq_mean_sub_cost g v hw (M.channel_sum F he) ψ hi
    exact (eq_sub_iff_add_eq.mp heq).symm
  · intro z f hf
    exact (mean_normalize _ _).trans (M.piece_mean F he z (hw z) ψ hf)

end QuantumVDW.Walls.Field
