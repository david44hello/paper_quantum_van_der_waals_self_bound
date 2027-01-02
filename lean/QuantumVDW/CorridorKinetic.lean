module

public import QuantumVDW.CorridorMask

/-!
# Kinetic cost inside the retained region
## version 0.10 — 20261226. Outside the region the retained gradient vanishes. Inside, dropping the discarded terms from the localization identity costs only the squared gradients of the one-particle masks.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Corridor.Mask
open Slice Truncate GridCut
variable {d n : ℕ} {g : Gas d} {D E : Set (Pt d)} {k m : ℝ} {w : Mask d}

lemma outside_grad (hf : w.Fits D E m k) (ψ : Sector g n) (σ : Fin (g.spin^n))
    (a : Fin n → Bool) (x : Position d n) {i : Fin n} (hi : i ∈ fiber a true)
    (hx : x i ∉ D) (j : Fin d) :
    (w.piece ψ a).grad σ i j x = 0 := by
  have h0 : w.weight a x = 0 := by
    by_contra h
    exact hx (hf.inside (kept_mem hf h hi))
  have h1 : fderiv ℝ (w.weight a) x (dir i j) = 0 := by
    unfold weight dir
    rw [amplitude_partial w.smooth]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [ite_eq_left rfl,(Finset.mem_filter.mp hi).2,hf.flat _ hx]
    rfl
  simp only [piece,mulSmooth,h0,h1,Complex.ofReal_zero,zero_mul,add_zero]

lemma inside_grad (hf : w.Fits D E m k) (ψ : Sector g n) (σ : Fin (g.spin^n))
    (a : Fin n → Bool) (x : Position d n) :
    gradPart (w.piece ψ a) σ (fiber a true) x ≤
      gradPart (w.piece ψ a) σ (selected D x) x := by
  unfold gradPart
  let S := fiber a true ∩ selected D x
  have he : (∑ i ∈ S, ∑ j, ‖(w.piece ψ a).grad σ i j x‖^2) =
      ∑ i ∈ fiber a true, ∑ j, ‖(w.piece ψ a).grad σ i j x‖^2 := by
    refine Finset.sum_subset Finset.inter_subset_left fun i hi hn => ?_
    have hx : x i ∉ D := fun h => hn (Finset.mem_inter.mpr ⟨hi,mem_selected.mpr h⟩)
    exact Finset.sum_eq_zero fun j _ => by simp [outside_grad hf ψ σ a x hi hx j]
  rw [← he]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma total_grad (w : Mask d) (ψ : Sector g n) (σ : Fin (g.spin^n)) (x : Position d n)
    (i : Fin n) (j : Fin d) :
    (∑ a, ‖(w.piece ψ a).grad σ i j x‖ ^ 2) = ‖ψ.grad σ i j x‖ ^ 2 +
      (∑ z, fderiv ℝ (w.u z) (x i) (Pi.single j 1) ^ 2) * ‖ψ.val σ x‖ ^ 2 := by
  have he := Localization.sum_norm_sq (fun a : Fin n → Bool => (w.mult a).smooth)
    w.unity x (dir i j) (ψ.grad σ i j x) (ψ.val σ x)
  have ht : (∑ a, (fderiv ℝ (w.weight a) x (dir i j))^2) =
      ∑ z, (fderiv ℝ (w.u z) (x i) (Pi.single j 1))^2 :=
    sum_sq_partial w.smooth w.squares x i (Pi.single j 1)
  rw [ht] at he
  exact he

lemma kinetic (hf : w.Fits D E m k) (ψ : Sector g n) (σ : Fin (g.spin^n))
    (x : Position d n) (hx : ψ.val σ x ≠ 0 → separated x) :
    (∑ a, gradPart (w.piece ψ a) σ (fiber a true) x) ≤
      gradPart ψ σ (selected D x) x + k * ‖ψ.val σ x‖^2 := by
  refine (Finset.sum_le_sum (fun a _ => inside_grad hf ψ σ a x)).trans ?_
  unfold gradPart
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Bool)))
    (t := (Finset.univ : Finset (Fin d))), total_grad]
  simp only [Finset.sum_add_distrib,← Finset.sum_mul]
  refine add_le_add le_rfl ?_
  by_cases h0 : ψ.val σ x = 0
  · simp [h0]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (hf.price n x (hx h0))) (sq_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

end QuantumVDW.Corridor.Mask
