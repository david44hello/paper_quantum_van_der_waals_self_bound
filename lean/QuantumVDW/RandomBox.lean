module

public import QuantumVDW.Comparison

/-! # Sampling a uniform box after sampling an assignment -/

@[expose] public section

noncomputable section
namespace QuantumVDW.GridCut

variable {Ω Z : Type} [Fintype Ω] [Fintype Z]

/-- Values on assignments with zero probability can be set to zero.
The resulting finite law has the size bound everywhere. -/
theorem random_box (w : Law Ω) (N : Ω → Z → ℕ) {b : ℝ} (hb : 0 ≤ b)
    (hne : 0 < (Fintype.card Z : ℝ)) (hN : ∀ a, w.weight a ≠ 0 → ∀ z, (N a z : ℝ) ≤ b) :
    ∃ (m : ℕ) (p : Law (Fin m)) (k : Fin m → ℕ),
      (∀ i, (k i : ℝ) ≤ b) ∧
      ∀ f : ℕ → ℝ, p.mean (fun i => f (k i)) =
        (∑ a, (∑ z, f (N a z)) * w.weight a) / Fintype.card Z := by
  classical
  let e := (Fintype.equivFin (Ω × Z)).symm
  let M := Fintype.card (Ω × Z)
  let q := fun i : Fin M => w.weight (e i).1 / Fintype.card Z
  let k := fun i : Fin M => if w.weight (e i).1 = 0 then 0 else N (e i).1 (e i).2
  have htotal : ∑ i, q i = 1 := by
    unfold q
    rw [Equiv.sum_comp e (fun a => w.weight a.1 / Fintype.card Z), Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
      ← Finset.sum_div, w.total]
    field_simp
  let p : Law (Fin M) := ⟨q,fun i => div_nonneg (w.nonneg _) hne.le,htotal⟩
  refine ⟨M,p,k,?_,?_⟩
  · intro i
    unfold k
    split_ifs with h
    · simpa using hb
    · exact hN _ h _
  · intro f
    have he (i : Fin M) : p.weight i * f (k i) =
        f (N (e i).1 (e i).2) * w.weight (e i).1 / Fintype.card Z := by
      change q i * f (k i) = _
      unfold q k
      split_ifs with h
      · simp [h]
      · ring
    rw [Law.mean]
    simp_rw [he]
    rw [Equiv.sum_comp e (fun a => f (N a.1 a.2) * w.weight a.1 / Fintype.card Z),
      Fintype.sum_prod_type]
    simp only [← Finset.sum_div, ← Finset.sum_mul]

end QuantumVDW.GridCut
