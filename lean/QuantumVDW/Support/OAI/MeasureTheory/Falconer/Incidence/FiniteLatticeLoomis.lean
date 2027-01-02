module

public import QuantumVDW.Support.OAI.MeasureTheory.Falconer.Incidence.WeightedLoomisBase

@[expose] public section

namespace OAI

/-! # The finite lattice Loomis–Whitney inequality used in the manuscript -/
namespace Falconer
open scoped BigOperators

theorem finite_loomis_whitney_card {X : Type*} [Fintype X] [DecidableEq X]
    (n : ℕ) (hn : 1 ≤ n) (S : Finset (Fin (n+1) → X)) :
    S.card^n ≤ ∏ i : Fin (n+1), (S.image (eraseFinCoordinate i)).card := by
  classical
  let f : Fin (n+1) → (Fin n → X) → ℝ := fun i y =>
    if y ∈ S.image (eraseFinCoordinate i) then 1 else 0
  have hf : ∀ i y, 0 ≤ f i y := by intro i y; dsimp [f]; positivity
  have hpoint : ∀ z : Fin (n+1) → X,
      (if z ∈ S then (1:ℝ) else 0) ≤ ∏ i : Fin (n+1), (f i (eraseFinCoordinate i z))^(1/(n:ℝ)) := by
    intro z
    by_cases hz : z ∈ S
    · have hm : ∀ i : Fin (n+1), eraseFinCoordinate i z ∈ S.image (eraseFinCoordinate i) :=
        fun i => Finset.mem_image.mpr ⟨z,hz,rfl⟩
      simp only [hz,ite_true,f,hm,Real.one_rpow,Finset.prod_const_one,le_refl]
    · simp only [hz,ite_false]
      exact Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hf _ _) _)
  have hcount : (S.card:ℝ) ≤
      ∏ i : Fin (n+1), ((S.image (eraseFinCoordinate i)).card:ℝ)^(1/(n:ℝ)) := by
    calc
      _ = ∑ z : Fin (n+1) → X, if z ∈ S then (1:ℝ) else 0 := by simp
      _ ≤ ∑ z : Fin (n+1) → X, ∏ i : Fin (n+1), (f i (eraseFinCoordinate i z))^(1/(n:ℝ)) :=
        Finset.sum_le_sum (fun z _ => hpoint z)
      _ ≤ ∏ i : Fin (n+1), (∑ y : Fin n → X, f i y)^(1/(n:ℝ)) :=
        finite_weighted_loomis_whitney n hn f hf
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i _
        congr 1
        change (∑ y : Fin n → X, if y ∈ S.image (eraseFinCoordinate i) then (1:ℝ) else 0) = _
        simp only [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter]
  have hpower := pow_le_pow_left₀ (Nat.cast_nonneg S.card) hcount n
  have hright : (∏ i : Fin (n+1), ((S.image (eraseFinCoordinate i)).card:ℝ)^(1/(n:ℝ)))^n =
      ∏ i : Fin (n+1), ((S.image (eraseFinCoordinate i)).card:ℝ) := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [one_div]
    exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega)
  rw [hright] at hpower
  exact_mod_cast hpower

end Falconer
end OAI
