module

public import Mathlib
public import QuantumVDW.Tensor

/-!
# Inner products of symmetrized products
## version 0.10 — 20261226

For mixtures: products of orthogonal waves are orthogonal, and a product with `n` particles in `A`
is supported where exactly `n` particles are in `A`.
-/

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology ENNReal ComplexConjugate

noncomputable section

namespace QuantumVDW.Tensor

/-- Two families that are constant on the left cosets of `H` and live on the same coset. -/
theorem conj_sum_mul_sum_of_coset {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (F K : G → ℂ)
    (hF : ∀ p k, k ∈ H → F (p * k) = F p) (hK : ∀ p k, k ∈ H → K (p * k) = K p)
    (hFF : ∀ p q, F p ≠ 0 → F q ≠ 0 → p⁻¹ * q ∈ H)
    (hFK : ∀ p q, F p ≠ 0 → K q ≠ 0 → p⁻¹ * q ∈ H) :
    conj (∑ p, F p) * ∑ p, K p = (Nat.card H : ℂ) * ∑ p, conj (F p) * K p := by
  classical
  by_cases hz : ∀ p, F p = 0
  · simp [hz]
  push Not at hz
  obtain ⟨p, hp⟩ := hz
  have keyF : ∀ k, F (p * k) = if k ∈ H then F p else 0 := by
    intro k
    split_ifs with hk
    · exact hF p k hk
    · by_contra hne
      exact hk (by simpa using hFF p (p * k) hp hne)
  have keyK : ∀ k, K (p * k) = if k ∈ H then K p else 0 := by
    intro k
    split_ifs with hk
    · exact hK p k hk
    · by_contra hne
      exact hk (by simpa using hFK p (p * k) hp hne)
  have hcard : Nat.card H = (Finset.univ.filter (fun k => k ∈ H)).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _
  rw [← Equiv.sum_comp (Equiv.mulLeft p) F, ← Equiv.sum_comp (Equiv.mulLeft p) K,
    ← Equiv.sum_comp (Equiv.mulLeft p) (fun q => conj (F q) * K q)]
  simp only [Equiv.coe_mulLeft, keyF, keyK]
  have hmul : ∀ k, conj (if k ∈ H then F p else 0) * (if k ∈ H then K p else 0) =
      if k ∈ H then conj (F p) * K p else 0 := by
    intro k; split_ifs <;> simp
  simp only [hmul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard, map_mul, map_natCast]
  ring

variable {d n m : ℕ} {g : Gas d} {A B : Set (Pt d)} {ψ ψ' : Sector g n} {χ χ' : Sector g m}
  {R : ℝ}

theorem conj_character_mul_self (st : Statistics) (p : Equiv.Perm (Fin n)) :
    conj (st.character p) * st.character p = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_character]
  simp

/-- All orders of the particles, for one product: signs, and which particles are in `A`. -/
theorem ae_orders (hψ : g.normalized A ψ) (hχ : g.normalized B χ) (τ : Spins g.spin (n + m)) :
    ∀ᵐ x : Position d (n + m), (∀ p k : Equiv.Perm (Fin (n + m)), k ∈ block n m →
        prodVal g ψ χ (τ ∘ ⇑(p * k)) (x ∘ ⇑(p * k)) =
          g.statistics.character k * prodVal g ψ χ (τ ∘ p) (x ∘ p)) ∧
      ∀ p : Equiv.Perm (Fin (n + m)), prodVal g ψ χ (τ ∘ p) (x ∘ p) ≠ 0 →
        (∀ i, x (p (Fin.castAdd m i)) ∈ A) ∧ ∀ i, x (p (Fin.natAdd n i)) ∈ B := by
  refine Filter.Eventually.and ?_ ?_
  · refine ae_all_iff.2 fun p => ae_all_iff.2 fun k => ?_
    by_cases hk : k ∈ block n m
    · filter_upwards [ae_perm p (prodVal_sym hψ hχ hk (τ ∘ p))] with x hx _
      exact hx
    · exact .of_forall fun x h => absurd h hk
  · refine ae_all_iff.2 fun p => ?_
    filter_upwards [ae_perm p (prodVal_supp hψ hχ (τ ∘ p))] with x hx hne
    exact ⟨(hx hne).1.2, (hx hne).2.2⟩

theorem mem_block_of_supports (hAB : Disjoint A B) {x : Position d (n + m)}
    {p q : Equiv.Perm (Fin (n + m))} (hp : ∀ i, x (p (Fin.natAdd n i)) ∈ B)
    (hq : ∀ i, x (q (Fin.castAdd m i)) ∈ A) : p⁻¹ * q ∈ block n m := by
  apply mem_block_of_left
  intro i hi
  by_contra hlt
  obtain ⟨i0, rfl⟩ : ∃ i0 : Fin n, i = Fin.castAdd m i0 := ⟨⟨i, hi⟩, by ext; simp⟩
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin m, (p⁻¹ * q) (Fin.castAdd m i0) = Fin.natAdd n j0 := by
    refine ⟨⟨((p⁻¹ * q) (Fin.castAdd m i0)).val - n, by omega⟩, ?_⟩
    ext
    simp only [Fin.val_natAdd]
    omega
  have h3 : p (Fin.natAdd n j0) = q (Fin.castAdd m i0) := by rw [← hj0]; simp
  exact Set.disjoint_left.1 hAB (hq i0) (h3 ▸ hp j0)

theorem ae_overlap (hAB : Disjoint A B) (hψ : g.normalized A ψ) (hχ : g.normalized B χ)
    (hψ' : g.normalized A ψ') (hχ' : g.normalized B χ') (τ : Spins g.spin (n + m)) :
    ∀ᵐ x : Position d (n + m),
      conj ((product g ψ χ).val (spinIndex g (n + m) τ) x) *
          (product g ψ' χ').val (spinIndex g (n + m) τ) x =
        ∑ p : Equiv.Perm (Fin (n + m)), ((scale n m ^ 2 * (Nat.card (block n m) : ℝ) : ℝ) : ℂ) *
          (conj (prodVal g ψ χ (τ ∘ p) (x ∘ p)) * prodVal g ψ' χ' (τ ∘ p) (x ∘ p)) := by
  filter_upwards [ae_orders hψ hχ τ, ae_orders hψ' hχ' τ] with x h1 h2
  have key := conj_sum_mul_sum_of_coset (block n m)
    (fun p => g.statistics.character p * prodVal g ψ χ (τ ∘ p) (x ∘ p))
    (fun p => g.statistics.character p * prodVal g ψ' χ' (τ ∘ p) (x ∘ p))
    (fun p k hk => by
      simp only [h1.1 p k hk, character_mul]
      linear_combination (g.statistics.character p * prodVal g ψ χ (τ ∘ p) (x ∘ p)) *
        character_mul_self g.statistics k)
    (fun p k hk => by
      simp only [h2.1 p k hk, character_mul]
      linear_combination (g.statistics.character p * prodVal g ψ' χ' (τ ∘ p) (x ∘ p)) *
        character_mul_self g.statistics k)
    (fun p q hp hq => mem_block_of_supports hAB (h1.2 p (right_ne_zero_of_mul hp)).2
      (h1.2 q (right_ne_zero_of_mul hq)).1)
    (fun p q hp hq => mem_block_of_supports hAB (h1.2 p (right_ne_zero_of_mul hp)).2
      (h2.2 q (right_ne_zero_of_mul hq)).1)
  have h3 : ∀ p : Equiv.Perm (Fin (n + m)),
      conj (g.statistics.character p * prodVal g ψ χ (τ ∘ p) (x ∘ p)) *
        (g.statistics.character p * prodVal g ψ' χ' (τ ∘ p) (x ∘ p)) =
      conj (prodVal g ψ χ (τ ∘ p) (x ∘ p)) * prodVal g ψ' χ' (τ ∘ p) (x ∘ p) := by
    intro p
    rw [map_mul]
    linear_combination (conj (prodVal g ψ χ (τ ∘ p) (x ∘ p)) * prodVal g ψ' χ' (τ ∘ p) (x ∘ p)) *
      conj_character_mul_self g.statistics p
  simp only [h3] at key
  rw [product_val, product_val, map_mul, Complex.conj_ofReal, mul_mul_mul_comm, key,
    ← Finset.mul_sum]
  push_cast
  ring

theorem integral_split_complex (f : Position d n → ℂ) (h : Position d m → ℂ) :
    (∫ x : Position d (n + m), f (x ∘ Fin.castAdd m) * h (x ∘ Fin.natAdd n)) =
      (∫ x, f x) * ∫ x, h x := by
  rw [← integral_prod_mul (μ := (volume : Measure (Position d n)))
    (ν := (volume : Measure (Position d m))) f h]
  exact (measurePreserving_splitE (d := d) (n := n) (m := m)).integral_comp
    (splitE d n m).toHomeomorph.measurableEmbedding (fun p => f p.1 * h p.2)

theorem sum_spins_complex (f : Fin (g.spin ^ n) → ℂ) (h : Fin (g.spin ^ m) → ℂ) :
    ∑ τ : Spins g.spin (n + m), f (spinIndex g n (τ ∘ Fin.castAdd m)) *
      h (spinIndex g m (τ ∘ Fin.natAdd n)) = (∑ k, f k) * ∑ k, h k := by
  let e : Spins g.spin (n + m) ≃ Spins g.spin n × Spins g.spin m := (Fin.appendEquiv n m).symm
  calc _ = ∑ τ, (fun q : Spins g.spin n × Spins g.spin m =>
            f (spinIndex g n q.1) * h (spinIndex g m q.2)) (e τ) := rfl
    _ = ∑ q : Spins g.spin n × Spins g.spin m, f (spinIndex g n q.1) * h (spinIndex g m q.2) :=
        Equiv.sum_comp e (fun q : Spins g.spin n × Spins g.spin m =>
          f (spinIndex g n q.1) * h (spinIndex g m q.2))
    _ = _ := by
        rw [Fintype.sum_prod_type, ← Equiv.sum_comp (spinIndex g n) f,
          ← Equiv.sum_comp (spinIndex g m) h, Finset.sum_mul_sum]

theorem overlap_prodVal (ψ ψ' : Sector g n) (χ χ' : Sector g m) :
    ∑ τ, ∫ x, conj (prodVal g ψ χ τ x) * prodVal g ψ' χ' τ x =
      ψ.overlap ψ' * χ.overlap χ' := by
  rw [Wave.overlap, Wave.overlap, ← sum_spins_complex]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← integral_split_complex]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [prodVal, map_mul]
  ring

/-- **Inner products of products.** -/
theorem overlap_product (hAB : Disjoint A B) (hψ : g.normalized A ψ) (hχ : g.normalized B χ)
    (hψ' : g.normalized A ψ') (hχ' : g.normalized B χ') :
    (product g ψ χ).overlap (product g ψ' χ') = ψ.overlap ψ' * χ.overlap χ' := by
  let I : Spins g.spin (n + m) → ℂ :=
    fun τ => ∫ x, conj (prodVal g ψ χ τ x) * prodVal g ψ' χ' τ x
  let r : ℂ := ((scale n m ^ 2 * (Nat.card (block n m) : ℝ) : ℝ) : ℂ)
  have hint : ∀ τ : Spins g.spin (n + m),
      Integrable fun x => conj (prodVal g ψ χ τ x) * prodVal g ψ' χ' τ x := fun τ =>
    (memLp_prodVal g ψ χ τ).star.integrable_mul (memLp_prodVal g ψ' χ' τ)
  have h1 : ∀ τ : Spins g.spin (n + m),
      (∫ x, conj ((product g ψ χ).val (spinIndex g (n + m) τ) x) *
        (product g ψ' χ').val (spinIndex g (n + m) τ) x) =
      ∑ p : Equiv.Perm (Fin (n + m)), r * I (τ ∘ p) := by
    intro τ
    rw [integral_congr_ae (ae_overlap hAB hψ hχ hψ' hχ' τ), integral_finsetSum]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [integral_const_mul, integral_perm p
        (fun y => conj (prodVal g ψ χ (τ ∘ p) y) * prodVal g ψ' χ' (τ ∘ p) y)]
    · intro p _
      exact ((measurePreserving_permE p).integrable_comp_of_integrable (hint (τ ∘ p))).const_mul _
  have h2 : ∀ p : Equiv.Perm (Fin (n + m)), ∑ τ, r * I (τ ∘ p) = r * ∑ τ, I τ := by
    intro p
    rw [← Finset.mul_sum]
    congr 1
    exact (Equiv.arrowCongr p.symm (Equiv.refl (Fin g.spin))).sum_comp I
  have h3 : ((n + m).factorial : ℂ) * r = 1 := by
    have h4 := scale_sq n m
    have h5 : ((n + m).factorial : ℝ) * (scale n m ^ 2 * (Nat.card (block n m) : ℝ)) = 1 := by
      rw [← h4]; ring
    have h6 := congrArg (fun t : ℝ => (t : ℂ)) h5
    simp only [Complex.ofReal_mul (((n + m).factorial : ℕ) : ℝ), Complex.ofReal_natCast,
      Complex.ofReal_one] at h6
    exact h6
  rw [Wave.overlap, ← Equiv.sum_comp (spinIndex g (n + m)), Finset.sum_congr rfl fun τ _ => h1 τ,
    Finset.sum_comm]
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← mul_assoc, h3, one_mul]
  exact overlap_prodVal ψ ψ' χ χ'

/-- Exactly `n` of the particles of the product are in `A`. So products with different numbers of
particles in `A` have disjoint supports. -/
theorem count_product (hAB : Disjoint A B) (hψ : g.normalized A ψ) (hχ : g.normalized B χ)
    (σ : Fin (g.spin ^ (n + m))) : ∀ᵐ x : Position d (n + m), (product g ψ χ).val σ x ≠ 0 →
      Nat.card {i // x i ∈ A} = n := by
  obtain ⟨τ, rfl⟩ := (spinIndex g (n + m)).surjective σ
  filter_upwards [ae_orders hψ hχ τ] with x hx hne
  rw [product_val] at hne
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
  obtain ⟨h1, h2⟩ := hx.2 p (right_ne_zero_of_mul hp)
  let f : Fin n → {i // x i ∈ A} := fun i => ⟨p (Fin.castAdd m i), h1 i⟩
  have hf : Bijective f := by
    constructor
    · intro i j hij
      exact Fin.castAdd_injective n m (p.injective (congrArg Subtype.val hij))
    · rintro ⟨i, hi⟩
      obtain ⟨j, rfl⟩ := p.surjective i
      induction j using Fin.addCases with
      | left j => exact ⟨j, rfl⟩
      | right j => exact absurd (h2 j) (Set.disjoint_left.1 hAB hi)
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_fin]

end QuantumVDW.Tensor
