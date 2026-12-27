module

public import Mathlib
public import QuantumVDW.Support.OAI.MeasureTheory.Falconer.Incidence.FiniteLatticeLoomis

/-! # An isoperimetric estimate on a finite discrete torus -/

@[expose] public section

open OAI.Falconer
namespace QuantumVDW.Torus

abbrev Block (d ν : ℕ) := Fin d → ZMod ν

variable {d ν : ℕ}

def along (x : Block d ν) (i : Fin d) (k : ℕ) : Block d ν :=
  Function.update x i (x i + k)

lemma along_zero (x : Block d ν) (i : Fin d) : along x i 0 = x := by
  simp [along]

lemma along_succ (x : Block d ν) (i : Fin d) (k : ℕ) :
    along x i (k+1) = along (along x i k) i 1 := by
  simp [along, add_assoc]

variable [NeZero ν]

lemma whole_line_card {A : Finset (Block d ν)} {x : Block d ν} {i : Fin d}
    (h : ∀ k, along x i k ∈ A) : ν ≤ A.card := by
  let f : ZMod ν → Block d ν := fun t => Function.update x i (x i + t)
  have inj : Function.Injective f := by
    intro s t he
    simpa [f] using congrFun he i
  have sub : Finset.univ.image f ⊆ A := by
    intro z hz
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
    simpa [f, along] using h t.val
  have hc := Finset.card_le_card sub
  rwa [Finset.card_image_of_injective _ inj, Finset.card_univ, ZMod.card] at hc

lemma exits_line (A : Finset (Block d ν)) (hA : A.card < ν) {x : Block d ν}
    (hx : x ∈ A) (i : Fin d) :
    ∃ k : ℕ, along x i k ∈ A ∧ along x i (k+1) ∉ A := by
  by_contra! h
  refine hA.not_ge (whole_line_card (x := x) (i := i) ?_)
  intro k
  induction k with
  | zero => rwa [along_zero]
  | succ k ih => exact h k ih

variable {n : ℕ}

/-- Every axis-parallel line meeting A also meets its exterior vertex boundary. -/
lemma projected_subset (A Γ : Finset (Block (n+1) ν)) (hA : A.card < ν)
    (boundary : ∀ x ∈ A, ∀ i, along x i 1 ∉ A → along x i 1 ∈ Γ)
    (i : Fin (n+1)) :
    A.image (eraseFinCoordinate i) ⊆ Γ.image (eraseFinCoordinate i) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨k, hk, hk'⟩ := exits_line A hA hx i
  refine Finset.mem_image.mpr ⟨along x i (k+1), ?_, ?_⟩
  · rw [along_succ] at hk' ⊢
    exact boundary _ hk i hk'
  · funext j
    simp [eraseFinCoordinate, along, Fin.succAbove_ne]

/-- The boundary estimate in the proof of the lower surface bound, in integer form. -/
theorem exterior_power (hn : 1 ≤ n) (A Γ : Finset (Block (n+1) ν)) (hA : A.card < ν)
    (boundary : ∀ x ∈ A, ∀ i, along x i 1 ∉ A → along x i 1 ∈ Γ) :
    A.card ^ n ≤ Γ.card ^ (n+1) := by
  refine (finite_loomis_whitney_card n hn A).trans ?_
  calc
    _ ≤ ∏ _i : Fin (n+1), Γ.card :=
      Finset.prod_le_prod fun i _ =>
        (Finset.card_le_card (projected_subset A Γ hA boundary i)).trans Finset.card_image_le
    _ = Γ.card ^ (n + 1) := by simp

theorem exterior_lower (hd : 2 ≤ d) (A Γ : Finset (Block d ν)) (hA : A.card < ν)
    (boundary : ∀ x ∈ A, ∀ i, along x i 1 ∉ A → along x i 1 ∈ Γ) :
    (A.card : ℝ) ^ (((d : ℝ) - 1) / d) ≤ Γ.card := by
  cases d with
  | zero => omega
  | succ n =>
    have hp : (A.card : ℝ)^n ≤ (Γ.card : ℝ)^(n+1) := by
      exact_mod_cast exterior_power (by omega) A Γ hA boundary
    have he : (((n+1 : ℕ) : ℝ) - 1) / (n+1 : ℕ) = (n : ℝ) * (((n+1 : ℕ) : ℝ)⁻¹) := by
      rw [div_eq_mul_inv, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [he, Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]
    refine le_of_pow_le_pow_left₀ (show n+1 ≠ 0 by omega) (by positivity) ?_
    rw [Real.rpow_inv_natCast_pow (by positivity) (by omega)]
    exact hp

end QuantumVDW.Torus
