module

public import QuantumVDW.CutEstimate

/-! # Upper surface bound as a consequence of self-binding -/

@[expose] public section
open Filter Topology Set
namespace QuantumVDW

variable {d : ℕ} {g : Gas d} {α μ r : ℝ}

lemma energy_le_linear (g : Gas d) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    g.E α γ n ≤ g.bottom (fun _ => 0) 1 * n := by
  induction n with
  | zero =>
    obtain ⟨_,_,hv⟩ := Packing.finiteRange_potential g α hγ
    simp [Gas.E,bottom_zero hv g]
  | succ n ih =>
    have hs := subadditive_energy g α hγ n 1
    have he : g.E α γ 1 = g.bottom (fun _ => 0) 1 := one_particle g _
    rw [Nat.cast_succ]
    linarith

/-- The upper inequality of Theorem 1.4 needs only the self-binding
conclusion of Theorem 1.3, with no separate box or spectral hypotheses. -/
theorem surface_upper_of_binding (bound : SelfBinding g) (h : SelfBoundData g α μ r) :
    ∃ C > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∃ z : ℝ,
      z < 0 ∧ Tendsto (fun n : ℕ => g.E α γ n / n) atTop (𝓝 z) ∧
      ∀ n : ℕ, g.E α γ n - z * n ≤ C * surfaceScale d γ n := by
  obtain ⟨a,ha,b,hb,D,hD,γ₁,hγ₁,hgood⟩ := good_of_bulk h
    (bulk_of_cut bound h (GridCut.cube_cut g h.strength h.repulsive))
  obtain ⟨γ₂,hγ₂,hbound⟩ := bound α μ r h 1 one_pos
  let e := g.bottom (fun _ => 0) 1
  have hA : 0 < 1 + |μ| + |e| := by positivity
  obtain ⟨C,hC,hall⟩ := Surface.upper_bound_of_multiples g.dim hA ha hb hD
  refine ⟨C,hC,min γ₁ γ₂,lt_min hγ₁ hγ₂,fun γ hγ hγ' => ?_⟩
  obtain ⟨z,hz,hz0,-,-,-,-,hlim⟩ := hbound γ hγ (le_min_iff.mp hγ').2
  obtain ⟨l,hl,hlγ,hj⟩ := hgood γ hγ (le_min_iff.mp hγ').1 z hlim
  refine ⟨z,hz0,hlim,hall γ l (fun n => g.E α γ n - z * n) hγ hl hlγ ?_ ?_ hj⟩
  · intro m n
    simp only [Nat.cast_add,mul_add]
    linarith [subadditive_energy g α hγ m n]
  · intro n
    have hcoeff : e - z ≤ 1 + |μ| + |e| := by
      linarith [le_abs_self e,neg_le_abs μ,(abs_le.mp hz).1]
    have hlinear : g.E α γ n ≤ e * n := energy_le_linear g α hγ n
    linarith [mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end QuantumVDW
