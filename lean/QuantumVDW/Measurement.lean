module

public import Mathlib
public import QuantumVDW.Measurement.Core
public import QuantumVDW.Measurement.Labels
public import QuantumVDW.Measurement.LabelsZero
public import QuantumVDW.Measurement.Product

/-!
# The cost of the measurement: the finite calculus part

Version 0.10 (20261226), for "Quantum van der Waals", Lemma 3.2, Proposition 4.2 (c), Lemma 7.1
and Lemma 7.10.

The two main results are `exists_measurement_cost` and `exists_measurement_cost_zero`. They
combine the explicit label probabilities with the finite inequalities. Their only hypothesis on
the geometry is the influence implication. The factor `|∇_x m̃_b| ≤ C γ^{d+1}`, the sum over the
particles and the mean value over the configuration `X` are not treated here.
-/

@[expose] public section

open Finset
open scoped ContDiff

namespace QuantumVDW.Measurement

variable {𝔅 Z : Type*} [Fintype 𝔅] [DecidableEq 𝔅] [Fintype Z] [DecidableEq Z]

/-- **Proposition 4.2 (c)** for the explicit labels, with the constant `128 (K / ζ)^2 B^2`,
where `K` is a bound for `|ψ'|`. -/
theorem measurement_cost_labels {ψ : ℝ → ℝ} (hψ : IsCutoff ψ) {B ζ K : ℝ} (hζ : 0 < ζ)
    (hB : 0 ≤ B) (hK : ∀ s, |deriv ψ s| ≤ K) (ρ₁ ρ₂ : ℝ) (F : (𝔅 → Fin 3) → Z)
    (V : 𝔅 → (𝔅 → Fin 3) → Prop) [∀ b, DecidablePred (V b)] (hV : Influence F V) (m : 𝔅 → ℝ) :
    ∑ b, ∑ z, partialPartitionProb (labelProb ψ B ζ ρ₁ ρ₂) F m b z ^ 2
        / partitionProb (labelProb ψ B ζ ρ₁ ρ₂) F m z
      ≤ 128 * (K / ζ) ^ 2 * B ^ 2 * ∑ b, eventProb (labelProb ψ B ζ ρ₁ ρ₂) m (V b) := by
  refine (partition_cost_sum
    (fun a => (contDiff_labelProb hψ hζ ρ₁ ρ₂ a).differentiable (by norm_num))
    (fun a s => (labelProb_pos ψ B ζ ρ₁ ρ₂ a s).le) (sum_labelProb ψ B ζ ρ₁ ρ₂)
    (labelProb_derivBound hψ hζ ρ₁ ρ₂ hB hK) F V hV m).trans (le_of_eq ?_)
  ring

/-- **Proposition 4.2 (c)**: the constant depends only on `ψ` and `ζ`, not on `B`, the number of
the blocks, the densities or the partition. -/
theorem exists_measurement_cost {ψ : ℝ → ℝ} (hψ : IsCutoff ψ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ C, 0 ≤ C ∧ ∀ (𝔅 Z : Type) [Fintype 𝔅] [DecidableEq 𝔅] [Fintype Z] [DecidableEq Z]
      (B ρ₁ ρ₂ : ℝ), 0 ≤ B → ∀ (F : (𝔅 → Fin 3) → Z) (V : 𝔅 → (𝔅 → Fin 3) → Prop)
      [∀ b, DecidablePred (V b)], Influence F V → ∀ m : 𝔅 → ℝ,
      ∑ b, ∑ z, partialPartitionProb (labelProb ψ B ζ ρ₁ ρ₂) F m b z ^ 2
          / partitionProb (labelProb ψ B ζ ρ₁ ρ₂) F m z
        ≤ C * B ^ 2 * ∑ b, eventProb (labelProb ψ B ζ ρ₁ ρ₂) m (V b) := by
  obtain ⟨K, -, hK⟩ := hψ.exists_bound
  exact ⟨128 * (K / ζ) ^ 2, by positivity, fun _ _ _ _ _ _ _ ρ₁ ρ₂ hB F V _ hV m =>
    measurement_cost_labels hψ hζ hB hK ρ₁ ρ₂ F V hV m⟩

/-- **Lemma 7.10** for the explicit labels, for each block. `V b g` means `b ∈ Γ` and `Vp b g`
means `b ∈ Γ₊`. The hypothesis `hplus` is the remark in the paper that `b ∈ Γ` and
`m̃_b > 3 ξ` give `b ∈ Γ₊`. The constant depends only on `χ₀` and `η = h / B`. -/
theorem exists_measurement_cost_zero {χ η : ℝ → ℝ} {ξ ζ ρ : ℝ}
    (hp : IsLabelProfile χ η ξ ζ ρ) :
    ∃ C, 0 ≤ C ∧ ∀ (𝔅 Z : Type) [Fintype 𝔅] [DecidableEq 𝔅] [Fintype Z] [DecidableEq Z]
      (B : ℝ), 1 ≤ B → ∀ (F : (𝔅 → Fin 2) → Z) (V Vp : 𝔅 → (𝔅 → Fin 2) → Prop)
      [∀ b, DecidablePred (Vp b)], InfluenceZero F V → ∀ m : 𝔅 → ℝ,
      (∀ b g, 3 * ξ < m b → V b g → Vp b g) → ∀ b,
      ∑ z, partialPartitionProb (labelProb₀ χ η B) F m b z ^ 2
          / partitionProb (labelProb₀ χ η B) F m z
        ≤ C * B ^ 2 * eventProb (labelProb₀ χ η B) m (fun g => g b = 0 ∧ Vp b g) := by
  obtain ⟨C, hC0, hC⟩ := hp.exists_sq_deriv_le
  refine ⟨2 * C, by positivity, fun 𝔅 Z _ _ _ _ B hB F V Vp _ hV m hplus b => ?_⟩
  refine (two_label_partition_cost (K := C * B ^ 2) (by positivity)
    (fun a => (hp.contDiff_labelProb₀ B a).differentiable (by norm_num))
    (fun a s => hp.labelProb₀_nonneg B a s) (labelProb₀_add χ η B) (fun s => (hC B hB s).2)
    (fun s => (hC B hB s).1) F V Vp hV m b ?_).trans (le_of_eq (by ring))
  rcases le_or_gt (m b) (3 * ξ) with h | h
  · exact Or.inl fun a => hp.deriv_eq_zero B h a
  · exact Or.inr fun g => hplus b g h

/-! ## The labels in a family -/

omit [Fintype Z] [DecidableEq Z] in
open Classical in
/-- **Lemma 3.2 (a)** for the label of the block `b` in the random family of labels. -/
theorem false_label_family_le {ψ : ℝ → ℝ} (hψ : IsCutoff ψ) {B ζ ρ₁ ρ₂ : ℝ} (hζ : 0 < ζ)
    (hB : 0 ≤ B) (hρ : 4 * ζ ≤ |ρ₁ - ρ₂|) (m : 𝔅 → ℝ) (b : 𝔅) :
    eventProb (labelProb ψ B ζ ρ₁ ρ₂) m (fun g => IsFalseLabel ζ ρ₁ ρ₂ (m b) (g b))
      ≤ Real.exp (-B / 2) := by
  rw [eventProb_label (sum_labelProb ψ B ζ ρ₁ ρ₂) m b (IsFalseLabel ζ ρ₁ ρ₂ (m b))]
  exact false_label_prob_le hψ hζ ρ₁ ρ₂ hB hρ (m b)

omit [Fintype Z] [DecidableEq Z] in
open Classical in
/-- **Lemma 7.1 (b)** for the label of the block `b` in the random family of labels. -/
theorem false_label_family_zero_le {χ η : ℝ → ℝ} {ξ ζ ρ : ℝ} (hp : IsLabelProfile χ η ξ ζ ρ)
    (B : ℝ) (m : 𝔅 → ℝ) (b : 𝔅) :
    eventProb (labelProb₀ χ η B) m (fun g => IsFalseLabel₀ ζ ρ (m b) (g b)) ≤ Real.exp (-B) := by
  rw [eventProb_label (fun s => by rw [Fin.sum_univ_two, labelProb₀_add]) m b
    (IsFalseLabel₀ ζ ρ (m b))]
  exact hp.false_label_le B (m b)

omit [Fintype Z] in
/-- The roots `χ_Π` are smooth in Section 4. -/
theorem contDiff_root {ψ : ℝ → ℝ} (hψ : IsCutoff ψ) {B ζ : ℝ} (hζ : 0 < ζ) (ρ₁ ρ₂ : ℝ)
    (F : (𝔅 → Fin 3) → Z) (z : Z) :
    ContDiff ℝ ∞ fun m => √(partitionProb (labelProb ψ B ζ ρ₁ ρ₂) F m z) :=
  contDiff_sqrt_partitionProb (contDiff_labelProb hψ hζ ρ₁ ρ₂) (labelProb_pos ψ B ζ ρ₁ ρ₂) F z

omit [Fintype Z] in
/-- The roots `χ_Π` are locally Lipschitz continuous in Section 7. -/
theorem locallyLipschitz_root {χ η : ℝ → ℝ} {ξ ζ ρ : ℝ} (hp : IsLabelProfile χ η ξ ζ ρ) (B : ℝ)
    (F : (𝔅 → Fin 2) → Z) (z : Z) :
    LocallyLipschitz fun m => √(partitionProb (labelProb₀ χ η B) F m z) :=
  locallyLipschitz_sqrt_partitionProb (hp.labelProb₀_nonneg B)
    (fun a => (hp.contDiff_sqrt_labelProb₀ B a).of_le (by norm_num)) F z

/-! ## Tests -/

section Tests

/-- The functions of the paper exist, with `ρ₂ = 1`, `ζ = 1/16` and `ξ = 1/64`. -/
example : ∃ χ η : ℝ → ℝ, IsLabelProfile χ η (1 / 64) (1 / 16) 1 :=
  ⟨_, _, exists_labelProfile (by norm_num) (by norm_num) (by norm_num)⟩

/-- Lemma 3.2 for `ρ₁ = 0`, `ρ₂ = 16`, `ζ = 1` and a concrete `ψ`. -/
example : ∃ C, 0 ≤ C ∧ ∀ B, 0 ≤ B → ∀ m,
    DerivBound (labelProb (fun s => Real.smoothTransition (s - 1)) B 1 0 16) (C * B) m := by
  obtain ⟨C, h0, h⟩ := lemma_3_2 isCutoff_smoothTransition one_pos 0 16 (by norm_num)
  exact ⟨C, h0, fun B hB => (h B hB).2.2⟩

/-- Two blocks, and the partition is the whole family of labels: with the trivial event the
influence implication holds. -/
example : Influence (fun g : Fin 2 → Fin 3 => g) fun _ _ => True :=
  fun _ _ _ _ _ => Or.inl trivial

/-- A partition that does not depend on the labels has no influence, even for the empty event,
and then the bound says that the cost is zero. -/
example : Influence (fun _ : Fin 2 → Fin 3 => ()) fun _ _ => False :=
  fun _ _ _ _ h => absurd rfl h

/-- The influence implication cannot be left out: it fails for the empty event if the partition
depends on a label. -/
example : ¬ Influence (fun g : Fin 2 → Fin 3 => g) fun _ _ => False := by
  intro h
  have := h 0 ![0, 0] ![1, 0] (by decide) (by decide)
  simp at this

/-- Two blocks, and the partition is the label of the block `0`. The event "the block is `0`" has
the influence property, and the cost is at most `2 C^2`, since only one block contributes. -/
example {p : Fin 3 → ℝ → ℝ} {C : ℝ} (hd : ∀ a, Differentiable ℝ (p a)) (hp : ∀ a s, 0 ≤ p a s)
    (hsum : ∀ s, ∑ a, p a s = 1) (hC : ∀ s, DerivBound p C s) (m : Fin 2 → ℝ) :
    ∑ b, ∑ z, partialPartitionProb p (fun g : Fin 2 → Fin 3 => g 0) m b z ^ 2
        / partitionProb p (fun g : Fin 2 → Fin 3 => g 0) m z ≤ 2 * C ^ 2 := by
  have hV : Influence (fun g : Fin 2 → Fin 3 => g 0) fun b _ => b = 0 := by
    intro b g g' h hne
    by_contra hb
    push Not at hb
    exact hne (h 0 (Ne.symm hb.1))
  refine (partition_cost_sum hd hp hsum hC _ _ hV m).trans (le_of_eq ?_)
  have h0 := eventProb_label hsum m 0 fun _ => True
  have h1 := eventProb_label hsum m 0 fun _ => False
  simp only [filter_true, filter_false, sum_empty, hsum] at h0 h1
  simp [Fin.sum_univ_two, h0, h1]

/-- One block, two labels with the probabilities `1 - s ^ 2` and `s ^ 2`, and the partition is the
label. At `s = 0` the outcome `1` has probability zero, and the quotient is `0 / 0 = 0`. -/
example : outcomeMass (fun _ : Unit => (1 : ℝ)) (fun _ a => a) ![1, 0] (1 : Fin 2) = 0 := by
  simp [outcomeMass, fiberSum, sum_filter]

/-- A check of the numbers: `p = (1/2, 1/2)`, `y = (-1/2, 1/2)`, `C = 1`. Both sides are exact:
the left side is `1` and the right side is `2`. -/
example : ∑ z : Fin 2, outcomeMass (fun _ : Unit => (1 : ℝ)) (fun _ a => a) ![-1 / 2, 1 / 2] z ^ 2
    / outcomeMass (fun _ : Unit => (1 : ℝ)) (fun _ a => a) ![1 / 2, 1 / 2] z = 1 := by
  simp [outcomeMass, fiberSum, sum_filter, Fin.sum_univ_two]
  norm_num

/-- The zero condition is needed for the convexity: without it the left side is `1` and the right
side is `1 / 2`. (`w = (1, 1)`, `y = (1, 1)`, `q = (0, 4)`.) -/
example : ¬ ((∑ i : Fin 2, (1 : ℝ) * (![1, 1] : Fin 2 → ℝ) i) ^ 2
    / (∑ i : Fin 2, 1 * (![0, 4] : Fin 2 → ℝ) i)
      ≤ ∑ i : Fin 2, 1 * ((![1, 1] : Fin 2 → ℝ) i ^ 2 / (![0, 4] : Fin 2 → ℝ) i)) := by
  norm_num [Fin.sum_univ_two]

end Tests

end QuantumVDW.Measurement
