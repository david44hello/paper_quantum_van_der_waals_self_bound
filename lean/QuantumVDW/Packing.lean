module

public import Mathlib
public import QuantumVDW.PackingCount
public import QuantumVDW.PackingStability
public import QuantumVDW.PackingUniform
public import QuantumVDW.Examples

/-!
# Closest packing and stability: concrete cases
version 0.10

The proofs are in `PackingCount`, `PackingStability` and `PackingUniform`. This file has the concrete examples.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace QuantumVDW.Packing

/-- One particle at most fits into the open square with side `1/2`. -/
theorem packingCount_half_square : packingCount 2 (1/2) = 1 := by
  refine le_antisymm ?_ (one_le_packingCount (by norm_num))
  obtain ⟨x, hx, hL⟩ := packingCount_attained 2 (1/2)
  by_contra h
  have hlt : 1 < packingCount 2 (1/2) := not_le.1 h
  let i : Fin (packingCount 2 (1/2)) := ⟨0, by omega⟩
  let j : Fin (packingCount 2 (1/2)) := ⟨1, hlt⟩
  have h1 := hx i j (by simp [i, j, Fin.ext_iff])
  have h2 : eucl (x i - x j) < 1 := by
    have a0 := hL i 0 (mem_univ _)
    have a1 := hL i 1 (mem_univ _)
    have b0 := hL j 0 (mem_univ _)
    have b1 := hL j 1 (mem_univ _)
    simp only [mem_Ioo] at a0 a1 b0 b1
    rw [eucl, Real.sqrt_lt' one_pos, Fin.sum_univ_two]
    simp only [Pi.sub_apply]
    nlinarith
  linarith

/-- Four particles fit into the open square with side `3`. -/
example : 4 ≤ packingCount 2 3 := by
  have h := packingCount_super (d := 2) (L := 1/2) (by norm_num) 2
  rw [packingCount_half_square] at h
  exact (by simpa using h : 4 ≤ packingCount 2 (2 * (1/2 + 1))).trans (by norm_num)

/-- There is no particle in the empty cube. -/
example : packingCount 3 0 = 0 := by
  obtain ⟨x, -, hL⟩ := packingCount_attained 3 0
  by_contra h
  have := hL ⟨0, Nat.pos_of_ne_zero h⟩ 0 (mem_univ _)
  simp only [mem_Ioo] at this
  linarith [this.1, this.2]

example : 0 < closePacking 3 ∧ closePacking 3 ≤ 216 :=
  ⟨closePacking_pos 3, (closePacking_le 3).trans (by norm_num)⟩

/-- The hard spheres with the scaled square well are stable. -/
example (s : Statistics) (T : ℝ) (hT : 0 ≤ T) : ∃ C, 0 ≤ C ∧ ∀ n, -C * n ≤ (hardSpheres s T hT).E 1 (1/4) n := by
  obtain ⟨C, hC, h, -⟩ := potential_stable (hardSpheres s T hT) 1 (γ := 1/4) (by norm_num)
  exact ⟨C, hC, h⟩

/-- In the ground state the pressure of the hard spheres in the cubes is bounded for all ranges `1/γ ≥ 1`. -/
example (s : Statistics) : ∃ C : ℝ, ∀ γ L : ℝ, 0 < γ → γ ≤ 1 → 1 ≤ L →
    (hardSpheres s 0 le_rfl).boxPressure ((hardSpheres s 0 le_rfl).potential 1 γ) 0 L ≤ C := by
  obtain ⟨C, -, h⟩ := uniform_ground_boxPressure_bounds (hardSpheres s 0 le_rfl) rfl
  exact ⟨_, fun γ L hγ hγ1 hL => (h 1 γ 0 L hγ hγ1 hL).2⟩

/-- The vacuum satisfies the hypothesis of the bounds, so they are not empty. -/
example (s : Statistics) (T : ℝ) (hT : 0 ≤ T) : (hardSpheres s T hT).normalized (cube 3 1) (vacuum _) ∧
    0 ≤ packingCount 3 1 :=
  ⟨vacuum_unit _ _, particles_le_packingCount (vacuum_unit (hardSpheres s T hT) (cube 3 1))⟩

end QuantumVDW.Packing
