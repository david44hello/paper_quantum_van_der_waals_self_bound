module

public import QuantumVDW.ScalarProof
public import QuantumVDW.Targets

/-! # The minimum of energy per particle and the vacuum kink -/

@[expose] public section

open Set

namespace QuantumVDW

variable {a : ℝ → EReal} {R α μ l r : ℝ}

def MinimumRatio (a : ℝ → EReal) (α μ : ℝ) : Prop :=
  IsLeast ((fun ρ : ℝ => (a ρ).toReal / ρ - α / 2 * ρ) ''
    {ρ | 0 < ρ ∧ a ρ < ⊤}) μ

theorem ratio_zero_contact (had : Admissible a R) (hmin : MinimumRatio a α μ) :
    Mx a α μ 0 := by
  refine ⟨had.zero_lt, fun σ hσ => ?_⟩
  rcases (had.mem_Icc hσ).1.eq_or_lt with hs | hs
  · rw [hs]
  have h : μ ≤ (a σ).toReal / σ - α / 2 * σ :=
    hmin.2 ⟨σ, ⟨hs, hσ⟩, rfl⟩
  rw [le_sub_iff_add_le, le_div_iff₀ hs] at h
  rw [had.zero, EReal.toReal_zero]
  linarith

theorem ratio_pressure_zero (had : Admissible a R) (hmin : MinimumRatio a α μ) :
    pv a α μ = 0 := by
  rw [had.pv_eq (ratio_zero_contact had hmin), had.zero]
  simp

theorem vacuum_left (had : Admissible a R) (hmin : MinimumRatio a α μ)
    (hk : KinkWith a α μ l r) : l = 0 := by
  obtain ⟨⟨hl, -⟩, -⟩ := had.kinkWith_iff.mp hk
  exact le_antisymm (hl.2 (ratio_zero_contact had hmin)) (had.mem_Icc hl.1.1).1

theorem minimum_of_vacuum (had : Admissible a R) (hk : KinkWith a α μ 0 r) :
    MinimumRatio a α μ := by
  obtain ⟨⟨hl, hr⟩, hpos⟩ := had.kinkWith_iff.mp hk
  have hzero : Mx a α μ 0 := hl.1
  have hright : Mx a α μ r := hr.1
  constructor
  · refine ⟨r, ⟨hpos, hright.1⟩, ?_⟩
    have h1 := hzero.2 r hright.1
    have h2 := hright.2 0 hzero.1
    rw [had.zero, EReal.toReal_zero] at h1 h2
    rw [sub_eq_iff_eq_add, div_eq_iff hpos.ne']
    linarith
  · rintro _ ⟨σ, ⟨hσ, hfin⟩, rfl⟩
    have h := hzero.2 σ hfin
    rw [had.zero, EReal.toReal_zero] at h
    rw [le_sub_iff_add_le, le_div_iff₀ hσ]
    linarith

/-- For a nondegenerate kink, (1.4) selects exactly those contacts with left endpoint zero. -/
theorem vacuum_iff_ratio (had : Admissible a R) (hk : NondegKink a α μ l r) :
    l = 0 ↔ MinimumRatio a α μ := by
  constructor
  · rintro rfl
    exact minimum_of_vacuum had hk.toKinkWith
  · exact fun h => vacuum_left had h hk.toKinkWith

end QuantumVDW
