module

public import QuantumVDW.CanonicalProduct
public import QuantumVDW.KacBounds

/-!
# Support of a product with prescribed particle counts
## version 0.10 — 20261226. Symmetrization may permute particles but it preserves the empirical counting measure on the cells.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Kac
open GridCut Tensor

variable {d t n m N : ℕ} {g : Gas d} {h : ℝ}

def arrangement (s : Finset (Cell d t)) (n : ℕ) (h : ℝ) (x : Position d N) : Prop :=
  ∃ a : Fin N → Cell d t, (∀ i, Fits h (a i) (x i)) ∧
    ∀ f : Cell d t → ℝ, ∑ i, f (a i) = ∑ b ∈ s, (n:ℝ) * f b

lemma full {x : Position d N} (ha : arrangement (t := t) Finset.univ n h x) : filled t n h x := by
  obtain ⟨a,ha,hc⟩ := ha
  refine ⟨a,ha,fun b => ?_⟩
  have he := hc (fun c => if c = b then 1 else 0)
  rw [sum_count a (fun c => if c = b then 1 else 0)] at he
  simpa using he

lemma unpermute {x : Position d N} {s : Finset (Cell d t)}
    (π : Equiv.Perm (Fin N)) (ha : arrangement s n h (x ∘ π)) : arrangement s n h x := by
  obtain ⟨a,hf,he⟩ := ha
  refine ⟨a ∘ π.symm,fun i => ?_,fun f => ?_⟩
  · simpa using hf (π.symm i)
  · exact (Equiv.sum_comp π.symm (fun i => f (a i))).trans (he f)

lemma add_cell {x : Position d (m+n)} {s : Finset (Cell d t)} {b : Cell d t} (hb : b ∉ s)
    (ha : arrangement s n h (x ∘ Fin.castAdd n))
    (hf : ∀ i : Fin n, Fits h b (x (Fin.natAdd m i))) :
    arrangement (insert b s) n h x := by
  obtain ⟨a,hc,he⟩ := ha
  let A : Fin (m+n) → Cell d t := Fin.addCases a (fun _ => b)
  refine ⟨A,fun i => ?_,fun f => ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa [A] using hc i
    | right i => simpa [A] using hf i
  · rw [Fin.sum_univ_add,Finset.sum_insert hb]
    simp [A,he,add_comm]

lemma product_arrangement {ψ : Sector g m} {χ : Sector g n}
    {s : Finset (Cell d t)} {b : Cell d t} (hb : b ∉ s)
    (ha : ∀ σ, ∀ᵐ x, ψ.val σ x ≠ 0 → arrangement s n h x)
    (hf : ∀ σ, ∀ᵐ x, χ.val σ x ≠ 0 → ∀ i, Fits h b (x i))
    (σ : Fin (g.spin ^ (m+n))) :
    ∀ᵐ x, (Tensor.product g ψ χ).val σ x ≠ 0 → arrangement (insert b s) n h x := by
  obtain ⟨τ,rfl⟩ := (spinIndex g (m+n)).surjective σ
  have h1 := ae_all_iff.mpr fun p : Equiv.Perm (Fin (m+n)) =>
    ae_perm p (ae_left (m := n) (ha (spinIndex g m ((τ ∘ p) ∘ Fin.castAdd n))))
  have h2 := ae_all_iff.mpr fun p : Equiv.Perm (Fin (m+n)) =>
    ae_perm p (ae_right (n := m) (hf (spinIndex g n ((τ ∘ p) ∘ Fin.natAdd m))))
  filter_upwards [h1,h2] with x hx hy hne
  rw [product_val] at hne
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
  have ht := right_ne_zero_of_mul hp
  exact unpermute p (add_cell hb (hx p (left_ne_zero_of_mul ht)) (hy p (right_ne_zero_of_mul ht)))

end QuantumVDW.Kac
