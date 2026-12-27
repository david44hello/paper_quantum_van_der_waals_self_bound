module

public import QuantumVDW.ModeEntropy
public import QuantumVDW.CellCharge

/-!
# The local reference energy of the labeled state
## version 0.10 — 20261226. Summing over labels retains the full kinetic energy and counts just the pairs with a common label.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Modes
open Slice

variable {d n : ℕ} {g : Gas d} {Z : Type} [Fintype Z] [DecidableEq Z]

omit [Fintype Z] in
lemma pairs_eq (v : Pt d → ℝ) (a : Fin n → Z) (z : Z) (x : Position d n) :
    pairs v a z x = interaction v (x ∘ left (frame (fiber a z))) := by
  rw [interaction_frame]
  simp only [pairs,fiber,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : a i = z
  · rw [ite_eq_left hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp_all
  · simp [hi]

omit [Fintype Z] in
lemma local_pair_int {ψ : Sector g n} (hp : ∀ σ, ∀ᵐ x, ψ.val σ x ≠ 0 → separated x)
    (a : Fin n → Z) (z : Z) (σ) :
    Integrable fun x => pairs g.φ a z x * ‖ψ.val σ x‖ ^ 2 := by
  simp_rw [pairs_eq]
  exact potential_integrable g.short ψ hp (left_injective _) σ

lemma sum_local (a : Fin n → Z) {ψ : Sector g n} (hp : ∀ σ, ∀ᵐ x, ψ.val σ x ≠ 0 → separated x) :
    (∑ z, localEnergy g a z ψ) = g.K * ψ.kinetic + meanPotential ψ (sameBox g.φ a) := by
  rw [show (∑ z, localEnergy g a z ψ) =
      g.K * (∑ z, ∑ σ, ∑ i, if a i = z then (∑ j, ∫ x, ‖ψ.grad σ i j x‖ ^ 2) else 0) +
      (∑ z, ∑ σ, ∫ x, pairs g.φ a z x * ‖ψ.val σ x‖ ^ 2) by
    simp only [localEnergy,Finset.sum_add_distrib,← Finset.mul_sum]]
  congr 1
  · congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    simp
  · rw [meanPotential,Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← integral_finsetSum _ (fun z _ => local_pair_int hp a z σ)]
    exact integral_congr_ae (.of_forall fun x => by
      simp only [← Finset.sum_mul,pairs_eq,sum_interaction_fiber])

theorem sum_local_bound {v : Pt d → ℝ} {R c : ℝ} (hv : IsShortForce v R) (a : Fin n → Z)
    {ψ : Sector g n} (hp : ∀ σ, ∀ᵐ x, ψ.val σ x ≠ 0 → separated x)
    (hc : ∀ σ, ∀ᵐ x, ψ.val σ x ≠ 0 → sameBox g.φ a x - interaction v x ≤ c) :
    (∑ z, localEnergy g a z ψ) ≤ g.energy v ψ + c * ψ.mass := by
  obtain ⟨_,hb⟩ := hv.finiteRange
  have hi := Localization.pairIntegrable_of_finiteRange hb hv.measurable ψ hp
  rw [sum_local a hp,Gas.energy,add_assoc]
  refine add_le_add le_rfl ?_
  rw [Wave.pair,meanPotential,Wave.mass,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun σ _ => ?_
  have h1 : Integrable (fun x => sameBox g.φ a x * ‖ψ.val σ x‖ ^ 2) := by
    have h := integrable_finsetSum Finset.univ (fun z _ => local_pair_int hp a z σ)
    simpa only [← Finset.sum_mul,pairs_eq,sum_interaction_fiber] using h
  have h2 := (Packing.integrable_norm_sq ψ σ).const_mul c
  rw [← integral_const_mul,← integral_add (hi σ) h2]
  refine integral_mono_ae h1 ((hi σ).add h2) ?_
  filter_upwards [hc σ] with x hx
  by_cases h : ψ.val σ x = 0
  · simp [h]
  · linarith [mul_le_mul_of_nonneg_right (hx h) (sq_nonneg ‖ψ.val σ x‖)]

lemma cost_sum {D : Z → Set (Pt d)} (w : State g n D) (F : ℕ → ℝ) :
    (∑ z, cost w F z) =
    ∑ i, w.p i * ∑ a, ((∑ z, localEnergy g a z (w.vec i a)) -
      (∑ z, F (number a z)) * (w.vec i a).mass) := by
  unfold cost
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp only [Finset.sum_sub_distrib,mul_comm (w.vec _ _).mass,← Finset.sum_mul]

end QuantumVDW.Modes
