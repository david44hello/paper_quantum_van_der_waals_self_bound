module

public import QuantumVDW.CorridorKinetic

/-!
# The price of creating a corridor
## version 0.10 — 20261226. The retained trial loses only the cost of removed particles and the kinetic localization error.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Corridor.Mask
open Slice Truncate GridCut

variable {d n : ℕ} {g : Gas d} {D E U : Set (Pt d)} {k m : ℝ} {w : Mask d}
  {v : Pt d → ℝ} {R C : ℝ} {ψ : Sector g n}

lemma norm_sum (w : Mask d) (ψ : Sector g n) (σ : Fin (g.spin^n)) (x : Position d n) :
    ∑ a, ‖(w.piece ψ a).val σ x‖^2 = ‖ψ.val σ x‖^2 := by
  change ∑ a, ‖(w.weight a x : ℂ) * ψ.val σ x‖^2 = _
  simp only [norm_sq_mul,← Finset.sum_mul,w.unity,one_mul]

lemma pointwise_net (hf : w.Fits D E m k) (hv : IsShortForce v R)
    (hc : 0 ≤ C) (hb : RowBound v C) (μ : ℝ) (ψ : Sector g n)
    (σ : Fin (g.spin^n)) (x : Position d n) (hx : ψ.val σ x ≠ 0 → separated x) :
    net v μ (selected D x) x * ‖ψ.val σ x‖^2 ≤
      (∑ a, net v μ (fiber a true) x * ‖(w.piece ψ a).val σ x‖^2) +
      (|μ|+C) * m * ‖ψ.val σ x‖^2 := by
  rw [← w.norm_sum ψ σ x,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases h0 : (w.piece ψ a).val σ x = 0
  · simp [h0]
  have hw : w.weight a x ≠ 0 := by simpa using left_ne_zero_of_mul h0
  have hs := hx (right_ne_zero_of_mul h0)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (removal hv.even hb μ hs (subset hf hw)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (fewer hf hw hs) (by positivity)))

lemma pointwise (hf : w.Fits D E m k) (hv : IsShortForce v R)
    (hc : 0 ≤ C) (hb : RowBound v C) (μ : ℝ) (ψ : Sector g n)
    (σ : Fin (g.spin^n)) (x : Position d n) (hx : ψ.val σ x ≠ 0 → separated x) :
    localNet g v μ ψ σ (selected D x) x ≤
      (∑ a, localNet g v μ (w.piece ψ a) σ (fiber a true) x) +
      ((|μ|+C) * m + g.K * k) * ‖ψ.val σ x‖^2 := by
  have hn := pointwise_net hf hv hc hb μ ψ σ x hx
  have hg := mul_le_mul_of_nonneg_left (kinetic hf ψ σ x hx) g.kinetic_pos.le
  simp only [localNet,Finset.sum_sub_distrib,← Finset.mul_sum]
  linarith

theorem energy (hf : w.Fits D E m k) (hv : IsShortForce v R) (hp : g.normalized U ψ)
    (hc : 0 ≤ C) (hb : RowBound v C) (μ : ℝ) :
    sharp g v μ ψ D ≤ w.payoff g v μ ψ + (|μ|+C)*m + g.K * k := by
  let L := (|μ|+C)*m + g.K*k
  let F := fun a σ x => localNet g v μ (w.piece ψ a) σ (fiber a true) x
  have hcore : Core ψ := fun σ => (hp.2.1 σ).mono fun _ hx hn => (hx hn).1
  have hi a σ : Integrable (F a σ) := localNet_int hv (w.groups hp a).1 μ σ (fiber a true)
  have hs (σ) : (∫ x, localNet g v μ ψ σ (selected D x) x) ≤
      (∑ a, ∫ x, F a σ x) + L * ∫ x, ‖ψ.val σ x‖^2 := by
    have h1 := integrable_finsetSum Finset.univ (fun a _ => hi a σ)
    have h2 := (Packing.integrable_norm_sq ψ σ).const_mul L
    rw [← integral_finsetSum _ (fun a _ => hi a σ),← integral_const_mul,← integral_add h1 h2]
    refine integral_mono_ae (integrate_selection hf.outer (localNet_int hv hcore μ σ))
      (h1.add h2) ?_
    filter_upwards [hcore σ] with x hx
    exact pointwise hf hv hc hb μ ψ σ x hx
  have ht := Finset.sum_le_sum (s := Finset.univ) fun σ _ => hs σ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,show (∑ σ, ∫ x, ‖ψ.val σ x‖^2) = 1 from hp.1,
    mul_one,Finset.sum_comm] at ht
  have he a : (∑ σ, ∫ x, F a σ x) = Kac.share g v μ (w.piece ψ a) (left (frame (fiber a true))) :=
    localNet_total hv (w.groups hp a).1 μ _
  simp_rw [he] at ht
  rw [add_assoc]
  exact ht

end QuantumVDW.Corridor.Mask
