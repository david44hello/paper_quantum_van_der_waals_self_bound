module

public import QuantumVDW.Removal

/-!
# Sharp restriction of the energy density
## version 0.10 — 20261226. A spatial restriction selects a measurable subset of the particle indices. No boundary condition is imposed on this energy.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Corridor
open Slice
variable {d n t : ℕ} {g : Gas d} {D : Set (Pt d)} {v : Pt d → ℝ}
  {R μ : ℝ} {ψ : Sector g n}

open Classical in
def selected (D : Set (Pt d)) (x : Position d n) := Finset.univ.filter (fun i => x i ∈ D)

@[simp] lemma mem_selected {x : Position d n} {i : Fin n} : i ∈ selected D x ↔ x i ∈ D := by
  simp [selected]

lemma selected_meas (hd : MeasurableSet D) (s : Finset (Fin n)) :
    MeasurableSet {x : Position d n | selected D x = s} := by
  have he : {x : Position d n | selected D x = s} =
      ⋂ i, {x | x i ∈ D ↔ i ∈ s} := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter,Finset.ext_iff,mem_selected]
  rw [he]
  refine MeasurableSet.iInter fun i => ?_
  by_cases h : i ∈ s
  · simp only [h,iff_true]
    exact measurable_pi_apply i hd
  · simp only [h,iff_false]
    exact (measurable_pi_apply i hd).compl

lemma integrate_selection (hd : MeasurableSet D)
    {f : Finset (Fin n) → Position d n → ℝ} (h : ∀ s, Integrable (f s)) :
    Integrable fun x => f (selected D x) x := by
  have he : (fun x => f (selected D x) x) =
      fun x => ∑ s, {y | selected D y = s}.indicator (f s) x := by
    funext x
    simp [indicator_apply]
  rw [he]
  exact integrable_finsetSum _ fun s _ => (h s).indicator (selected_meas hd s)

def gradPart (ψ : Sector g n) (σ : Fin (g.spin^n)) (s : Finset (Fin n)) (x : Position d n) :=
  ∑ i ∈ s, ∑ j, ‖ψ.grad σ i j x‖ ^ 2

def localNet (g : Gas d) (v : Pt d → ℝ) (μ : ℝ) (ψ : Sector g n)
    (σ : Fin (g.spin^n)) (s : Finset (Fin n)) (x : Position d n) :=
  net v μ s x * ‖ψ.val σ x‖^2 - g.K * gradPart ψ σ s x

def sharp (g : Gas d) (v : Pt d → ℝ) (μ : ℝ) (ψ : Sector g n) (D : Set (Pt d)) :=
  ∑ σ, ∫ x, localNet g v μ ψ σ (selected D x) x

lemma localNet_eq (g : Gas d) (v : Pt d → ℝ) (μ : ℝ) (ψ : Sector g n)
    (σ : Fin (g.spin^n)) (s : Finset (Fin n)) (x : Position d n) :
    localNet g v μ ψ σ s x = (μ*s.card - g.bottom v s.card)*‖ψ.val σ x‖^2 -
      charge g v ψ (left (frame s)) σ x := by
  unfold localNet net charge gradPart
  rw [sum_left s (fun i => ∑ j, ‖ψ.grad σ i j x‖^2)]
  ring

def Core (ψ : Sector g n) := ∀ σ, ∀ᵐ x, ψ.val σ x ≠ 0 → separated x

lemma localNet_int (hv : IsShortForce v R) (hp : Core ψ) (μ : ℝ) (σ : Fin (g.spin^n))
    (s : Finset (Fin n)) : Integrable (localNet g v μ ψ σ s) := by
  simp_rw [show localNet g v μ ψ σ s = _ from funext (localNet_eq g v μ ψ σ s)]
  exact ((Packing.integrable_norm_sq ψ σ).const_mul _).sub
    (charge_integrable hv ψ hp (left_injective _) σ)

lemma localNet_total (hv : IsShortForce v R) (hp : Core ψ) (μ : ℝ) (s : Finset (Fin n)) :
    (∑ σ, ∫ x, localNet g v μ ψ σ s x) = Kac.share g v μ ψ (left (frame s)) := by
  have he (σ) : (∫ x, localNet g v μ ψ σ s x) =
      (μ*s.card - g.bottom v s.card)*(∫ x, ‖ψ.val σ x‖^2) -
        ∫ x, charge g v ψ (left (frame s)) σ x := by
    simp_rw [localNet_eq]
    rw [integral_sub ((Packing.integrable_norm_sq ψ σ).const_mul _)
      (charge_integrable hv ψ hp (left_injective _) σ),integral_const_mul]
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,Kac.share,energyOn,Wave.mass]
  ring

def localCount (h : ℝ) (b : GridCut.Cell d t) (s : Finset (Fin n)) (x : Position d n) :=
  ∑ i ∈ s, Kac.unitCell h b (x i)

def sharpCount (ψ : Sector g n) (D : Set (Pt d)) (h : ℝ) (b : GridCut.Cell d t) :=
  meanPotential ψ (fun x => localCount h b (selected D x) x)

lemma localCount_eq (h : ℝ) (b : GridCut.Cell d t) (s : Finset (Fin n)) (x : Position d n) :
    localCount h b s x = Tensor.site (Kac.unitCell h b) (x ∘ left (frame s)) :=
  (sum_left s (fun i => Kac.unitCell h b (x i))).symm

lemma localCount_int (ψ : Sector g n) (h : ℝ) (b : GridCut.Cell d t) (s : Finset (Fin n)) :
    finitePotential ψ (localCount h b s) :=
  Tensor.integrable_bm ψ (Glue.BM.sum s fun i _ => (Kac.unitCell_bm h b).comp (measurable_pi_apply i))

end QuantumVDW.Corridor
