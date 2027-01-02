module

public import QuantumVDW.PackingTrial
public import QuantumVDW.Examples

/-!
# Two hard spheres in a cube of side three

version 0.10 — 20261226.
Concrete tests of `exists_trial`, for bosons and for fermions.
-/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace QuantumVDW.PackingTrial

/-- Two points on the diagonal, at Euclidean distance `2 √3`. -/
def twoPoints : Position 3 2 := ![fun _ => 1/2, fun _ => 5/2]

theorem twoPoints_mem (i : Fin 2) : twoPoints i ∈ cube 3 3 := by
  intro a _
  fin_cases i <;> norm_num [twoPoints]

theorem twoPoints_sep (i j : Fin 2) (hij : i ≠ j) : 1 < eucl (twoPoints i - twoPoints j) := by
  rw [eucl, Real.lt_sqrt zero_le_one]
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | norm_num [twoPoints, Fin.sum_univ_succ]

/-- Two spin-1/2 particles in the cube of side three, with either statistics. -/
theorem two_spheres (s : Statistics) :
    ∃ ψ : Sector (hardSpheres s 0 le_rfl) 2,
      (hardSpheres s 0 le_rfl).normalized (cube 3 3) ψ :=
  exists_trial _ 3 2 twoPoints twoPoints_mem twoPoints_sep

/-- The fermionic trial function is nonzero and changes sign under the exchange. -/
theorem two_fermions_sign :
    ∃ F : Position 3 2 → ℂ, F twoPoints ≠ 0 ∧
      F (twoPoints ∘ Equiv.swap 0 1) = -F twoPoints := by
  obtain ⟨F, _, _, hne, -, hperm, -⟩ :=
    exists_smooth_trial (hardSpheres .fermion 0 le_rfl) (isOpen_cube 3)
      (x := twoPoints) ⟨twoPoints_mem, twoPoints_sep⟩
  refine ⟨F, hne, ?_⟩
  rw [hperm]
  simp [hardSpheres, Statistics.character, Equiv.Perm.sign_swap]

/-- The requested statement, word for word. -/
example {d : ℕ} : ∀ (g : Gas d) (L : ℝ) (n : ℕ) (x : Position d n),
    (∀ i, x i ∈ cube d L) → (∀ i j, i ≠ j → 1 < eucl (x i - x j)) →
    ∃ ψ : Sector g n, g.normalized (cube d L) ψ :=
  exists_trial

end QuantumVDW.PackingTrial
