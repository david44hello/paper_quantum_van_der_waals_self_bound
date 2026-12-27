module

public import QuantumVDW.Model
public import QuantumVDW.SquareWell

@[expose] public section

open MeasureTheory Set
noncomputable section

namespace QuantumVDW

/-- Unit kinetic coefficient, two spin values and the normalized square well. -/
def hardSpheres (s : Statistics) (T : ℝ) (hT : 0 ≤ T) : Gas 3 where
  dim := by decide
  spin := 2
  spin_pos := by decide
  statistics := s
  K := 1
  kinetic_pos := one_pos
  T := T
  temp_nonneg := hT
  φ := 0
  r := 1
  short := isShortForce_zero
  J := squareWell 3
  long := isLongForce_squareWell
  unit_mass := integral_squareWell

theorem attractive_example (s : Statistics) (T : ℝ) (hT : 0 ≤ T) :
    ∃ x : Pt 3, 1 ≤ eucl x ∧ (hardSpheres s T hT).potential 1 (1/4) x < 0 := by
  let x : Pt 3 := ![2, 0, 0]
  have hx : eucl x = 2 := by
    norm_num [x, eucl, Fin.sum_univ_succ]
  have hy : (1/4 : ℝ) • x ∈ euclBall 3 := by
    change Real.sqrt _ ≤ 1
    refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
    norm_num [x, Fin.sum_univ_succ, Pi.smul_apply]
  refine ⟨x, by rw [hx]; norm_num, ?_⟩
  change (0 : ℝ) - 1 * (1/4)^3 * squareWell 3 ((1/4 : ℝ) • x) < 0
  rw [squareWell, ite_eq_left hy, sub_neg]
  have := volume_euclBall_pos (d := 3)
  positivity

variable {d : ℕ}

theorem empty_volume (d : ℕ) : volume (univ : Set (Position d 0)) = 1 := by
  rw [volume_pi]
  simp

def vacuum (g : Gas d) : Sector g 0 where
  val := fun _ _ => 1
  grad := fun _ _ _ _ => 0
  square := by
    intro σ
    let : IsFiniteMeasure (volume : Measure (Position d 0)) :=
      ⟨by rw [empty_volume]; simp⟩
    exact memLp_const _
  gradSquare := by intro σ i; exact Fin.elim0 i
  weak := by intro σ i; exact Fin.elim0 i

theorem vacuum_unit (g : Gas d) (D : Set (Pt d)) : g.normalized D (vacuum g) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Wave.mass, vacuum, integral_const, Measure.real, empty_volume]
    change Fintype.card (Fin (g.spin ^ 0)) = 1
    simp
  · intro σ
    exact Filter.Eventually.of_forall fun _ _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · intro π σ
    have : π = 1 := Subsingleton.elim _ _
    rw [this]
    cases h : g.statistics <;> simp [vacuum, Statistics.character]

theorem vacuum_energy (g : Gas d) (v : Pt d → ℝ) : g.energy v (vacuum g) = 0 := by
  simp [Gas.energy, Wave.kinetic, Wave.pair, interaction]

end QuantumVDW
