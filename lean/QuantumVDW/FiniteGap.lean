module

public import QuantumVDW.ShiftChain

/-!
# Attraction deficit for a finite mass
## version 0.10 — 20261226. The error multiplying the squared mass may be chosen as small as desired, at the cost of a smaller positive coefficient.
-/

@[expose] public section
open Set Filter Topology
noncomputable section
namespace QuantumVDW.Kac
open GridCut

variable {d : ℕ}

theorem finite_gap (g : Gas d) {κ : ℝ} (hκ : 0 < κ) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ n t : ℕ, ∀ a : Fin n → Cell d t,
        τ * (normSq a - κ * δ^d * (n:ℝ)^2) ≤ gap a g.J δ := by
  obtain ⟨A,hA,c,hc,hs⟩ := good_shifts g
  obtain ⟨L,hL⟩ := exists_nat_gt (1/(κ*c))
  have hL0 := lt_trans (by positivity) hL
  have h1 := (div_lt_iff₀ (by positivity)).mp hL
  let P := A * L * c
  have hP : 0 < P := by unfold P; positivity
  let C := ∑ i : Fin L, chain i.val
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => (chain_pos _).le
  refine ⟨P / (C + P),by positivity,(div_le_one (by positivity)).mpr
    (le_add_of_nonneg_left hC),?_⟩
  filter_upwards [hs,Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with δ hδ he n t a
  obtain ⟨m,base,hm,hb⟩ := hδ
  have hd : 0 < d := lt_of_lt_of_le (by decide) g.dim
  have hh := chain_total a hd g.long he.1 he.2 base
    (mul_pos (pow_pos he.1 d) hA) hb L
  have hnn : 0 ≤ normSq a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hl : P * normSq a ≤ δ^d * A * ((L:ℝ) * (m:ℝ)^d * normSq a) := by
    have h := mul_le_mul_of_nonneg_left hm (show 0 ≤ A * L * normSq a by positivity)
    unfold P
    linarith
  have hu : δ^d * A * (n:ℝ)^2 ≤ P * (κ * δ^d * (n:ℝ)^2) := by
    have h := mul_le_mul_of_nonneg_left h1.le
      (show 0 ≤ δ^d * A * (n:ℝ)^2 by have := he.1; positivity)
    unfold P
    linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hg := mul_nonneg hP.le (gap_nonneg a g.long he.1 he.2)
  change _ ≤ C * gap a g.J δ at hh
  linarith

end QuantumVDW.Kac
