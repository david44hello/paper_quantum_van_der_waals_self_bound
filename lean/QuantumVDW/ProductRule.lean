module

public import QuantumVDW.RegistryDefs
public import Mathlib

/-! # Squared derivatives of product partitions of unity -/

@[expose] public section
open Set Filter Topology
open scoped ContDiff

noncomputable section
namespace QuantumVDW.GridCut

variable {I Z E : Type*} [Fintype I] [DecidableEq I] [Fintype Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]


variable {u : Z → E → ℝ}

/-- Summing over every assignment leaves only the differentiated factor. -/
theorem sum_sq_partial (hu : ∀ z, ContDiff ℝ ∞ (u z)) (h : ∀ x, ∑ z, u z x ^ 2 = 1)
    (x : I → E) (i : I) (v : E) :
    ∑ a : I → Z, (fderiv ℝ (amplitude u a) x (Pi.single i v))^2 =
      ∑ z, (fderiv ℝ (u z) (x i) v)^2 := by
  simp only [amplitude_partial hu, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun j z =>
    (if j = i then fderiv ℝ (u z) (x j) v else u z (x j))^2)]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji,h]
  · simp


end QuantumVDW.GridCut
