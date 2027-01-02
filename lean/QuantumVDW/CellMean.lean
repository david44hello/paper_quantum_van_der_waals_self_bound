module

public import QuantumVDW.CellPay

/-!
# Exact averages of the one-cell and two-cell terms
## version 0.10 — 20261226. A finite measurable split justifies each rearrangement even for a wave with unbounded kinetic energy density.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Corridor
open Kac Slice

variable {d n : ℕ} {g : Gas d} {h R μ : ℝ} {v : Pt d → ℝ} {ψ : Sector g n}

lemma freePart_int (g : Gas d) (μ h : ℝ) (ψ : Sector g n) (σ : Fin (g.spin^n)) (b : Site d) :
    Integrable (freePart g μ h ψ σ b) := by
  unfold freePart occupants
  refine integrate_selection (f := fun s x => ∑ i ∈ s, (μ * ‖ψ.val σ x‖^2 -
    g.K * ∑ j, ‖ψ.grad σ i j x‖^2)) (measurable_box _ _) fun s => ?_
  exact integrable_finsetSum _ fun i _ => ((Packing.integrable_norm_sq ψ σ).const_mul μ).sub
    ((integrable_finsetSum _ fun j _ => Localization.integrable_grad_sq ψ σ i j).const_mul _)

lemma pairValue_int (hv : IsShortForce v R) (hp : Core ψ) (σ : Fin (g.spin^n)) (i j : Fin n) :
    Integrable fun x => pairValue v x i j * ‖ψ.val σ x‖^2 := by
  by_cases he : i = j
  · simp [pairValue,he]
  obtain ⟨B,hB⟩ := hv.bounded
  have hm : Measurable fun x : Position d n => pairValue v x i j := by
    simp only [pairValue,he,ne_eq,not_false_eq_true,ite_true]
    exact (hv.measurable.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))).neg
  have hi := Packing.integrable_norm_sq ψ σ
  refine (hi.const_mul B).mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards [hp σ] with x hx
  by_cases h0 : ψ.val σ x = 0
  · simp [h0]
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖ψ.val σ x‖),
      pairValue,ite_eq_left he,abs_neg]
    exact mul_le_mul_of_nonneg_right (hB _ (hx h0 i j he)) (sq_nonneg _)

lemma links_int (hv : IsShortForce v R) (hp : Core ψ) (h : ℝ) (b c : Site d) :
    finitePotential ψ (links v h b c) := by
  intro σ
  let F (s t : Finset (Fin n)) (x : Position d n) :=
    (∑ i ∈ s, ∑ j ∈ t, pairValue v x i j) * ‖ψ.val σ x‖^2
  refine integrate_selection (f := fun s x => F s (occupants h c x) x)
    (measurable_box h b) fun s =>
      integrate_selection (f := F s) (measurable_box h c) fun t => ?_
  simp only [F,Finset.sum_mul]
  exact integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => pairValue_int hv hp σ i j

lemma link_mean (hv : IsShortForce v R) (hp : Core ψ) (h : ℝ) (S : Finset (Site d))
    (σ : Fin (g.spin^n)) :
    (∫ x, (∑ b ∈ S, ∑ c ∈ S, links v h b c x * ‖ψ.val σ x‖^2) / 2) =
      (∑ b ∈ S, ∑ c ∈ S, ∫ x, links v h b c x * ‖ψ.val σ x‖^2) / 2 := by
  rw [integral_div,integral_finsetSum _
    (fun b _ => integrable_finsetSum _ (fun c _ => links_int hv hp h b c σ))]
  simp_rw [integral_finsetSum _ (fun c _ => links_int hv hp h _ c σ)]

theorem sharp_eq (hh : 0 < h) (hv : IsShortForce v R) (hp : Core ψ) (μ : ℝ)
    (S : Finset (Site d)) :
    sharp g v μ ψ (region h S) = (∑ b ∈ S, one g μ h ψ b) +
      (∑ b ∈ S, ∑ c ∈ S, two ψ v h b c) / 2 := by
  have hi σ := integrable_finsetSum S fun b _ => freePart_int g μ h ψ σ b
  have hj σ := (integrable_finsetSum S fun b _ =>
    integrable_finsetSum S fun c _ => links_int hv hp h b c σ).div_const (2:ℝ)
  unfold sharp
  simp_rw [split_net hh hv.even μ ψ _ S,integral_add (hi _) (hj _),link_mean hv hp h S,
    integral_finsetSum _ (fun b _ => freePart_int g μ h ψ _ b)]
  rw [Finset.sum_add_distrib,← Finset.sum_div]
  congr 1
  · exact Finset.sum_comm
  · rw [Finset.sum_comm]
    unfold two meanPotential
    exact congrArg (· / (2:ℝ)) (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

end QuantumVDW.Corridor
