module

public import QuantumVDW.MeasuredPieces
public import QuantumVDW.PhysicalLimit

/-!
# The square-root measurement without regularization
## version 0.10 — 20261226. Each directional derivative has a limit as the excess probability tends to zero, including where the limiting probability is zero.
-/

@[expose] public section
open Set MeasureTheory Filter Topology
noncomputable section
namespace QuantumVDW.Walls
open Measurement Truncate

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
  {d n R j : ℕ}

def noise (k : ℕ) : ℝ := 1/((k:ℝ)+1)

lemma noise_pos (k : ℕ) : 0 < noise k := by unfold noise; positivity

lemma noise_lim : Tendsto noise atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma denom_lim (Z : Type) [Fintype Z] : Tendsto (fun k => denom Z (noise k)) atTop (𝓝 1) := by
  simpa [denom] using ((noise_lim.const_mul (Fintype.card Z:ℝ)).const_add 1)

variable (F : (I → Fin 2) → Z)

lemma root_lim (z : Z) (m : I → ℝ) :
    Tendsto (fun k => amplitude F (noise k) z m) atTop (𝓝 (amplitude F 0 z m)) := by
  simpa [amplitude,denom] using
    ((noise_lim.const_add (partitionProb label F m z)).div (denom_lim Z) one_ne_zero).sqrt

lemma unperturbed (z : Z) (m : I → ℝ) : amplitude F 0 z m ^ 2 = partitionProb label F m z := by
  simp [amplitude,denom,Real.sq_sqrt (prob_nn F m z)]

lemma deriv_lim (z : Z) (m v : I → ℝ) :
    ∃ a : ℝ, Tendsto (fun k => fderiv ℝ (amplitude F (noise k) z) m v) atTop (𝓝 a) := by
  let T := ∑ b, v b * partialPartitionProb label F m b z
  have hp k : 0 < amplitude F (noise k) z m :=
    Real.sqrt_pos.mpr (div_pos (add_pos_of_nonneg_of_pos (prob_nn _ _ _) (noise_pos k))
      (denom_pos _ (noise_pos k)))
  have he k : fderiv ℝ (amplitude F (noise k) z) m v =
      T / denom Z (noise k) / (2 * amplitude F (noise k) z m) := by
    rw [eq_div_iff (by have := hp k; positivity),mul_comm]
    exact derivative_identity F (noise_pos k) z m v
  by_cases hz : partitionProb label F m z = 0
  · have h0 : T = 0 := Finset.sum_eq_zero fun b _ =>
      by rw [partialPartitionProb_eq_zero label_nn F m b z hz,mul_zero]
    refine ⟨0,tendsto_const_nhds.congr (fun k => ?_)⟩
    simp [he,h0]
  · have hne : amplitude F 0 z m ≠ 0 := by
      intro h
      exact hz (by rw [← unperturbed F,h]; norm_num)
    refine ⟨_,((tendsto_const_nhds (x := T)).div (denom_lim Z) one_ne_zero |>.div
      ((root_lim F z m).const_mul 2) (mul_ne_zero two_ne_zero hne)).congr fun k => (he k).symm⟩

lemma channel_deriv_lim (M : Field d n I) (z : Z) (x v : Position d n) :
    ∃ a : ℝ, Tendsto (fun k => fderiv ℝ (channel F (noise k) M.value z) x v) atTop (𝓝 a) := by
  obtain ⟨a,ha⟩ := deriv_lim F z (M.value x) (fderiv ℝ M.value x v)
  refine ⟨a,ha.congr fun k => ?_⟩
  rw [channel,fderiv_comp x ((smooth F (noise_pos k) z).differentiable (by simp) _)
    (M.regular.differentiable (by simp) _)]
  rfl

lemma uniform_fisher {loc : I → Site d} (hi : Function.Injective loc) (hf : Reads loc R j F) :
    ∃ K ≥ 0, ∀ m, fisher F m ≤ K := by
  obtain ⟨K,hK,H⟩ := visible_fisher
  let U := Finset.univ.image loc
  refine ⟨K*U.card,by positivity,fun m => ?_⟩
  refine (H d R j I Z loc hi F hf m U (fun i _ => Finset.mem_image_of_mem loc
    (Finset.mem_univ i))).trans (mul_le_mul_of_nonneg_left ?_ hK)
  refine ((draws m).mono (g := fun _ => (U.card:ℝ)) ?_).trans_eq ((draws m).constant _)
  intro l
  cases j
  · exact le_rfl
  · classical
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))

lemma uniform_derivative (M : Field d n I) (hf : Reads M.loc R j F) (v : Position d n) :
    ∃ K ≥ 0, ∀ k z x, (fderiv ℝ (channel F (noise k) M.value z) x v)^2 ≤ K := by
  obtain ⟨A,ha⟩ := M.bounded
  obtain ⟨K,hK,hk⟩ := uniform_fisher F M.injective hf
  have hA := (norm_nonneg _).trans (ha 0).1
  let C := A * ‖v‖
  have hc : 0 ≤ C := by unfold C; positivity
  let B := (Fintype.card I:ℝ) * C
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨B*C*K,by positivity,?_⟩
  intro k z x
  let u := fun _ : Unit => fderiv ℝ M.value x v
  have hu i : |u () i| ≤ C := (norm_le_pi_norm (u ()) i).trans
    (((fderiv ℝ M.value x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (ha x).2 (norm_nonneg _)))
  have h1 : ∀ a, ∑ i, |u a i| ≤ B := by
    intro a
    exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => hu i).trans_eq (by simp [B])
  have h2 : ∀ i, ∑ a, |u a i| ≤ C := fun i => by simpa using hu i
  have ht := (derivative_sum (noise_pos k) F (M.value x) u hb h1 h2).trans
    (mul_le_mul_of_nonneg_left (hk _) (mul_nonneg hb hc))
  rw [channel,fderiv_comp x ((smooth F (noise_pos k) z).differentiable (by simp) _)
    (M.regular.differentiable (by simp) _)]
  simp only [Fintype.sum_unique] at ht
  exact (Finset.single_le_sum (f := fun z => (fderiv ℝ (amplitude F (noise k) z) (M.value x) (u ()))^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ z)).trans ht

end QuantumVDW.Walls
