module

public import QuantumVDW.Measurement.Core

/-!
# Independent labels on a finite set of blocks

Version 0.10 (20261226). For a fixed configuration `X` the numbers `m b` (the paper's `m̃_b`) are
given, and the labels `g b` are independent with the probabilities `p (g b) (m b)`. The partition
is an arbitrary function `F` of the family of the labels. The derivative `∂_b` is the derivative
with respect to the number `m b`, all other numbers are fixed.
-/

@[expose] public section

open Finset
open scoped ContDiff

namespace QuantumVDW.Measurement

section Product

variable {𝔅 G Z : Type*} [Fintype 𝔅] [Fintype G] [DecidableEq Z]

/-- `P(g | X)` for a family `g` of labels. -/
def familyProb (p : G → ℝ → ℝ) (m : 𝔅 → ℝ) (g : 𝔅 → G) : ℝ := ∏ b, p (g b) (m b)

variable [DecidableEq 𝔅]

/-- `P(Π | X)`. -/
def partitionProb (p : G → ℝ → ℝ) (F : (𝔅 → G) → Z) (m : 𝔅 → ℝ) (z : Z) : ℝ :=
  ∑ g with F g = z, familyProb p m g

/-- `P(V | X)` for an event `V` of the labels. -/
def eventProb (p : G → ℝ → ℝ) (m : 𝔅 → ℝ) (V : (𝔅 → G) → Prop) [DecidablePred V] : ℝ :=
  ∑ g with V g, familyProb p m g

/-- `∂_b P(Π | X)`. -/
noncomputable def partialPartitionProb (p : G → ℝ → ℝ) (F : (𝔅 → G) → Z) (m : 𝔅 → ℝ) (b : 𝔅)
    (z : Z) : ℝ := deriv (fun s => partitionProb p F (Function.update m b s) z) (m b)

/-- The family with the label `a` at `b` and the labels `t` at all other blocks. -/
def glue (b : 𝔅) (t : {j // j ≠ b} → G) (a : G) : 𝔅 → G := (Equiv.funSplitAt b G).symm (a, t)

omit [Fintype 𝔅] [Fintype G] in
@[simp] theorem glue_self (b : 𝔅) (t : {j // j ≠ b} → G) (a : G) : glue b t a b = a := by
  simp [glue]

omit [Fintype 𝔅] [Fintype G] in
theorem glue_ne (b : 𝔅) (t : {j // j ≠ b} → G) (a : G) {j : 𝔅} (hj : j ≠ b) :
    glue b t a j = t ⟨j, hj⟩ := by simp [glue, hj]

/-- The probability of the labels of all other blocks. It does not depend on `m b`. -/
def restWeight (p : G → ℝ → ℝ) (m : 𝔅 → ℝ) (b : 𝔅) (t : {j // j ≠ b} → G) : ℝ :=
  ∏ j : {j // j ≠ b}, p (t j) (m j)

omit [Fintype G] in
theorem familyProb_glue (p : G → ℝ → ℝ) (m : 𝔅 → ℝ) (b : 𝔅) (t : {j // j ≠ b} → G) (a : G)
    (s : ℝ) : familyProb p (Function.update m b s) (glue b t a) = restWeight p m b t * p a s := by
  unfold familyProb restWeight
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ b, glue_self, Function.update_self, mul_comm]
  congr 1
  refine Fintype.prod_congr _ _ fun j => ?_
  rw [glue_ne b t a j.2, Function.update_of_ne j.2]

theorem sum_families (b : 𝔅) (φ : (𝔅 → G) → ℝ) :
    ∑ g, φ g = ∑ t : {j // j ≠ b} → G, ∑ a, φ (glue b t a) := by
  rw [← (Equiv.funSplitAt b G).symm.sum_comp φ, Fintype.sum_prod_type_right]
  rfl

/-- The sum over the families is an average over the other labels. -/
theorem partitionProb_update (p : G → ℝ → ℝ) (F : (𝔅 → G) → Z) (m : 𝔅 → ℝ) (b : 𝔅) (z : Z)
    (s : ℝ) : partitionProb p F (Function.update m b s) z
      = outcomeMass (restWeight p m b) (fun t a => F (glue b t a)) (fun a => p a s) z := by
  unfold partitionProb outcomeMass fiberSum
  rw [sum_filter, sum_families b]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum, sum_filter]
  exact sum_congr rfl fun a _ => by rw [familyProb_glue]

theorem partitionProb_eq (p : G → ℝ → ℝ) (F : (𝔅 → G) → Z) (m : 𝔅 → ℝ) (b : 𝔅) (z : Z) :
    partitionProb p F m z
      = outcomeMass (restWeight p m b) (fun t a => F (glue b t a)) (fun a => p a (m b)) z := by
  rw [← partitionProb_update, Function.update_eq_self]

theorem eventProb_eq (p : G → ℝ → ℝ) (m : 𝔅 → ℝ) (b : 𝔅) (V : (𝔅 → G) → Prop)
    [DecidablePred V] : eventProb p m V
      = ∑ t, restWeight p m b t * ∑ a with V (glue b t a), p a (m b) := by
  unfold eventProb
  rw [sum_filter, sum_families b]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  rw [← familyProb_glue, Function.update_eq_self]

omit [Fintype G] in
theorem restWeight_nonneg {p : G → ℝ → ℝ} (hp : ∀ a s, 0 ≤ p a s) (m : 𝔅 → ℝ) (b : 𝔅)
    (t : {j // j ≠ b} → G) : 0 ≤ restWeight p m b t := prod_nonneg fun _ _ => hp _ _

/-- The probabilities of the partitions sum to one. -/
theorem sum_partitionProb [Fintype Z] {p : G → ℝ → ℝ} (hsum : ∀ s, ∑ a, p a s = 1)
    (F : (𝔅 → G) → Z) (m : 𝔅 → ℝ) : ∑ z, partitionProb p F m z = 1 := by
  unfold partitionProb
  rw [Finset.sum_fiberwise]
  unfold familyProb
  rw [← Fintype.prod_sum fun b a => p a (m b)]
  simp [hsum]

/-- `P(Π | X)` is a smooth function of the numbers `m b`. -/
theorem contDiff_partitionProb {n : WithTop ℕ∞} {p : G → ℝ → ℝ} (hp : ∀ a, ContDiff ℝ n (p a))
    (F : (𝔅 → G) → Z) (z : Z) : ContDiff ℝ n fun m : 𝔅 → ℝ => partitionProb p F m z :=
  ContDiff.sum fun g _ => contDiff_prod fun b _ => by
    have hb : ContDiff ℝ n fun m : 𝔅 → ℝ => m b := by fun_prop
    exact (hp (g b)).comp hb

/-- The interface to the chain rule: the derivative of `P(Π | X)` in the direction `v` is
`∑ b, v b * ∂_b P(Π | X)`. -/
theorem fderiv_partitionProb_apply {p : G → ℝ → ℝ} (hp : ∀ a, ContDiff ℝ 1 (p a))
    (F : (𝔅 → G) → Z) (z : Z) (m v : 𝔅 → ℝ) :
    fderiv ℝ (fun m => partitionProb p F m z) m v
      = ∑ b, v b * partialPartitionProb p F m b z := by
  have hdiff := ((contDiff_partitionProb hp F z).differentiable one_ne_zero m).hasFDerivAt
  have hpart : ∀ b, partialPartitionProb p F m b z
      = fderiv ℝ (fun m => partitionProb p F m z) m (Pi.single b 1) := by
    intro b
    have h1 := hasDerivAt_update m b (m b)
    have h2 : HasFDerivAt (fun m => partitionProb p F m z)
        (fderiv ℝ (fun m => partitionProb p F m z) m) (Function.update m b (m b)) := by
      rw [Function.update_eq_self]; exact hdiff
    exact (h2.comp_hasDerivAt (m b) h1).deriv
  have hv : v = ∑ b, v b • (Pi.single b (1 : ℝ) : 𝔅 → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  simp_rw [hpart]
  conv_lhs => rw [hv, map_sum]
  exact sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]

/-- If all `π_g` are positive, then `P(Π | X)` is identically zero or positive everywhere. -/
theorem partitionProb_zero_or_pos {p : G → ℝ → ℝ} (hp : ∀ a s, 0 < p a s) (F : (𝔅 → G) → Z)
    (z : Z) : (∀ m, partitionProb p F m z = 0) ∨ ∀ m, 0 < partitionProb p F m z := by
  by_cases h : ∃ g, F g = z
  · obtain ⟨g, hg⟩ := h
    exact Or.inr fun m => sum_pos (fun g' _ => prod_pos fun b _ => hp _ _) ⟨g, by simp [hg]⟩
  · push Not at h
    exact Or.inl fun m => sum_eq_zero fun g hg => absurd (mem_filter.1 hg).2 (h g)

/-- If all `π_g` are positive, then the square root `χ_Π` of `P(Π | X)` is smooth. -/
theorem contDiff_sqrt_partitionProb {n : WithTop ℕ∞} {p : G → ℝ → ℝ}
    (hs : ∀ a, ContDiff ℝ n (p a)) (hp : ∀ a s, 0 < p a s) (F : (𝔅 → G) → Z) (z : Z) :
    ContDiff ℝ n fun m : 𝔅 → ℝ => √(partitionProb p F m z) := by
  rcases partitionProb_zero_or_pos hp F z with h | h
  · simp only [h, Real.sqrt_zero]
    exact contDiff_const
  · exact (contDiff_partitionProb hs F z).sqrt fun m => (h m).ne'

/-- If only the square roots of the `π_g` are smooth, as in Section 7, then `P(Π | X)` is a sum of
squares of smooth functions, and its square root is still locally Lipschitz continuous. -/
theorem locallyLipschitz_sqrt_partitionProb {p : G → ℝ → ℝ} (hp : ∀ a s, 0 ≤ p a s)
    (hs : ∀ a, ContDiff ℝ 1 fun s => √(p a s)) (F : (𝔅 → G) → Z) (z : Z) :
    LocallyLipschitz fun m : 𝔅 → ℝ => √(partitionProb p F m z) := by
  classical
  let r : (𝔅 → ℝ) → EuclideanSpace ℝ (𝔅 → G) := fun m =>
    WithLp.toLp 2 fun g => if F g = z then ∏ b, √(p (g b) (m b)) else 0
  have hr : ContDiff ℝ 1 r := by
    rw [contDiff_euclidean]
    intro g
    by_cases hg : F g = z
    · simp only [r, hg, ite_true]
      refine contDiff_prod fun b _ => ?_
      have hb : ContDiff ℝ 1 fun m : 𝔅 → ℝ => m b := by fun_prop
      exact (hs (g b)).comp hb
    · simp only [r, hg, ite_false]
      exact contDiff_const
  have e : (fun m : 𝔅 → ℝ => √(partitionProb p F m z)) = fun m => ‖r m‖ := by
    funext m
    rw [EuclideanSpace.norm_eq]
    congr 1
    unfold partitionProb familyProb
    rw [sum_filter]
    refine sum_congr rfl fun g _ => ?_
    by_cases hg : F g = z
    · simp only [r, hg, ite_true, Real.norm_eq_abs, sq_abs]
      rw [← prod_pow]
      exact prod_congr rfl fun b _ => (Real.sq_sqrt (hp _ _)).symm
    · simp [r, hg]
  rw [e]
  exact lipschitzWith_one_norm.locallyLipschitz.comp hr.locallyLipschitz

/-- The label at `b` has the law `p · (m b)`. -/
theorem eventProb_label {p : G → ℝ → ℝ} (hsum : ∀ s, ∑ a, p a s = 1) (m : 𝔅 → ℝ) (b : 𝔅)
    (P : G → Prop) [DecidablePred P] :
    eventProb p m (fun g => P (g b)) = ∑ a with P a, p a (m b) := by
  have hw : ∑ t, restWeight p m b t = 1 := by
    unfold restWeight
    rw [← Fintype.prod_sum fun (j : {j // j ≠ b}) a => p a (m j)]
    simp [hsum]
  rw [eventProb_eq p m b]
  simp only [glue_self]
  rw [← sum_mul, hw, one_mul]

/-- The exact influence implication of Lemma 4.1: if two families differ only at `b` and their
partitions are different, then `V b` holds for at least one of them. -/
def Influence (F : (𝔅 → G) → Z) (V : 𝔅 → (𝔅 → G) → Prop) : Prop :=
  ∀ b g g', (∀ j, j ≠ b → g j = g' j) → F g ≠ F g' → V b g ∨ V b g'

/-- **Proposition 4.2 (c) for independent labels**, one block. -/
theorem partition_cost [Fintype Z] {p : G → ℝ → ℝ} {C : ℝ} (hd : ∀ a, Differentiable ℝ (p a))
    (hp : ∀ a s, 0 ≤ p a s) (hsum : ∀ s, ∑ a, p a s = 1) (hC : ∀ s, DerivBound p C s)
    (F : (𝔅 → G) → Z) (V : 𝔅 → (𝔅 → G) → Prop) [∀ b, DecidablePred (V b)]
    (hV : Influence F V) (m : 𝔅 → ℝ) (b : 𝔅) :
    ∑ z, partialPartitionProb p F m b z ^ 2 / partitionProb p F m z
      ≤ 2 * C ^ 2 * eventProb p m (V b) := by
  unfold partialPartitionProb
  simp_rw [partitionProb_update, fun z => partitionProb_eq p F m b z, eventProb_eq p m b]
  exact measurement_cost (restWeight_nonneg hp m b) (fun a => hd a _) (fun a => hp a _) (hsum _)
    (hC _) (fun t a => F (glue b t a)) (fun t a => V b (glue b t a))
    fun t a a' => hV b _ _ fun j hj => by rw [glue_ne b t a hj, glue_ne b t a' hj]

/-- **Proposition 4.2 (c) for independent labels**, sum over the blocks. -/
theorem partition_cost_sum [Fintype Z] {p : G → ℝ → ℝ} {C : ℝ}
    (hd : ∀ a, Differentiable ℝ (p a)) (hp : ∀ a s, 0 ≤ p a s) (hsum : ∀ s, ∑ a, p a s = 1)
    (hC : ∀ s, DerivBound p C s) (F : (𝔅 → G) → Z) (V : 𝔅 → (𝔅 → G) → Prop)
    [∀ b, DecidablePred (V b)] (hV : Influence F V) (m : 𝔅 → ℝ) :
    ∑ b, ∑ z, partialPartitionProb p F m b z ^ 2 / partitionProb p F m z
      ≤ 2 * C ^ 2 * ∑ b, eventProb p m (V b) := by
  rw [mul_sum]
  exact sum_le_sum fun b _ => partition_cost hd hp hsum hC F V hV m b

/-- Where `P(Π | X) = 0`, all derivatives `∂_b P(Π | X)` are zero. -/
theorem partialPartitionProb_eq_zero {p : G → ℝ → ℝ} (hp : ∀ a s, 0 ≤ p a s)
    (F : (𝔅 → G) → Z) (m : 𝔅 → ℝ) (b : 𝔅) (z : Z)
    (h0 : partitionProb p F m z = 0) : partialPartitionProb p F m b z = 0 := by
  have hnn : ∀ s, 0 ≤ partitionProb p F (Function.update m b s) z := fun s =>
    sum_nonneg fun g _ => prod_nonneg fun _ _ => hp _ _
  have hmin : IsLocalMin (fun s => partitionProb p F (Function.update m b s) z) (m b) :=
    Filter.Eventually.of_forall fun s => by
      simp only [Function.update_eq_self, h0]
      exact hnn s
  exact hmin.deriv_eq_zero

end Product

section TwoLabelProduct

variable {𝔅 Z : Type*} [Fintype 𝔅] [DecidableEq 𝔅] [DecidableEq Z]

/-- The influence implication of Lemma 7.10: if two families differ only at `b`, where `g` has
the label `0`, and their partitions are different, then `b` is in a visible wall for `g`. -/
def InfluenceZero (F : (𝔅 → Fin 2) → Z) (V : 𝔅 → (𝔅 → Fin 2) → Prop) : Prop :=
  ∀ b g g', (∀ j, j ≠ b → g j = g' j) → g b = 0 → F g ≠ F g' → V b g

/-- **Lemma 7.10 for independent labels**, one block. `V b g` means `b ∈ Γ` and `Vp b g` means
`b ∈ Γ₊`, at the given configuration. They may differ only where both derivatives are zero. -/
theorem two_label_partition_cost [Fintype Z] {p : Fin 2 → ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ a, Differentiable ℝ (p a)) (hp : ∀ a s, 0 ≤ p a s) (hsum : ∀ s, p 0 s + p 1 s = 1)
    (h0 : ∀ s, deriv (p 0) s ^ 2 ≤ K * p 0 s ^ 2)
    (h1 : ∀ s, deriv (p 1) s ^ 2 ≤ K * (p 1 s * p 0 s))
    (F : (𝔅 → Fin 2) → Z) (V Vp : 𝔅 → (𝔅 → Fin 2) → Prop) [∀ b, DecidablePred (Vp b)]
    (hV : InfluenceZero F V) (m : 𝔅 → ℝ) (b : 𝔅)
    (hplus : (∀ a, deriv (p a) (m b) = 0) ∨ ∀ g, V b g → Vp b g) :
    ∑ z, partialPartitionProb p F m b z ^ 2 / partitionProb p F m z
      ≤ 2 * K * eventProb p m (fun g => g b = 0 ∧ Vp b g) := by
  unfold partialPartitionProb
  simp_rw [partitionProb_update, fun z => partitionProb_eq p F m b z, eventProb_eq p m b]
  have e : ∀ t : {j // j ≠ b} → Fin 2,
      ∑ a with glue b t a b = 0 ∧ Vp b (glue b t a), p a (m b)
        = if Vp b (glue b t 0) then p 0 (m b) else 0 := by
    intro t
    rw [sum_filter, Fin.sum_univ_two]
    simp
  simp_rw [e]
  refine two_label_cost (restWeight_nonneg hp m b) hK (fun a => hd a _) (fun a => hp a _) hsum
    (h0 _) (h1 _) (fun t a => F (glue b t a)) (fun t => Vp b (glue b t 0)) fun t ht => ?_
  rcases hplus with h | h
  · exact Or.inr h
  · exact Or.inl (h _ (hV b _ _ (fun j hj => by rw [glue_ne b t 0 hj, glue_ne b t 1 hj])
      (glue_self b t 0) ht))

end TwoLabelProduct

end QuantumVDW.Measurement
