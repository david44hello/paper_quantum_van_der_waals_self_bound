module

public import QuantumVDW.BulkTrials
public import QuantumVDW.LargeClusters

/-! # The trial-state estimate needed for the upper surface bound -/

@[expose] public section

open Filter Set Topology

namespace QuantumVDW

variable {d : ℕ} {g : Gas d} {α μ r : ℝ}

/-- Localization cost on a grid. The random variable counts particles in one
uniformly sampled piece. It is enough that the mean particle number equals
the original number divided by the number of pieces. -/
def CubeCut (g : Gas d) (α : ℝ) : Prop :=
  ∃ b > 0, ∃ C > 0, ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ h : ℝ, γ⁻¹ ≤ h →
    ∀ t : ℕ, 1 ≤ t → ∀ n : ℕ, ∀ ψ : Sector g n, g.normalized (cube d (t*h)) ψ →
      ∃ (m : ℕ) (w : Law (Fin m)) (N : Fin m → ℕ),
        (∀ i, (N i : ℝ) ≤ b * h^d) ∧
        w.mean (fun i => (N i : ℝ)) = (n : ℝ) / (t : ℝ)^d ∧
        w.mean (fun i => g.E α γ (N i)) ≤
          g.energy (g.potential α γ) ψ / (t : ℝ)^d + C * (h^(d-1) / γ)

theorem bulk_of_cut (bound : SelfBinding g) (data : SelfBoundData g α μ r)
    (cut : CubeCut g α) : BulkEstimate g α := by
  have hT := data.temp
  have had := ground_reference g hT
  obtain ⟨-,hr,-,-⟩ := scalarBasic _ _ had _ _ _ _ data.nondegenerate.toKinkWith
  obtain ⟨b,hb,C,hC,hcut⟩ := cut
  obtain ⟨γ₀,hγ₀,H⟩ := bound α μ r data (r/4) (by positivity)
  refine ⟨r/2,by positivity,b,hb,C+b,by positivity,min γ₀ 1,by positivity,?_⟩
  intro γ hγ hγ' z hlim
  obtain ⟨z',-,hbnd⟩ := H γ hγ (le_min_iff.mp hγ').1
  have he := tendsto_nhds_unique hlim hbnd.2.2.2.2.2
  subst z'
  refine ⟨γ⁻¹,inv_pos.mpr hγ,le_rfl,?_⟩
  intro j hj
  let h := (j : ℝ) * γ⁻¹
  have hh : 0 < h := (inv_pos.mpr hγ).trans_le hj
  let δ := (h * γ)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hlarge : Tendsto (fun t : ℕ => (t : ℝ) * h) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hh
  obtain ⟨t,⟨n,ψ,hψ,hd,hcost⟩,ht⟩ :=
    ((hlarge.eventually (bulk_at_binding data hγ hbnd hr hδ)).and (eventually_ge_atTop 1)).exists
  have ht0 : 0 < t := ht
  have ht' : 0 < (t : ℝ)^d := by positivity
  obtain ⟨m,w,N,hN,hm,hE⟩ := hcut γ hγ (le_min_iff.mp hγ').2 h hj t ht n ψ hψ
  refine ⟨m,w,N,hN,?_,?_⟩
  · rw [hm, le_div_iff₀ ht']
    rw [mul_pow] at hd
    linarith
  · have hN' : (n : ℝ) / (t : ℝ)^d ≤ b * h^d :=
      hm ▸ (w.mono hN).trans_eq (w.constant _)
    have hscale : δ * (b*h^d) = b * (h^(d-1) / γ) := by
      have hd1 := g.dim
      have hpow : h^d = h^(d-1) * h := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
      rw [hpow]
      unfold δ
      field_simp
    have hc' := (div_lt_div_of_pos_right hcost ht').le
    rw [sub_div, mul_div_assoc, mul_div_assoc] at hc'
    have he' := (mul_le_mul_of_nonneg_left hN' hδ.le).trans_eq hscale
    rw [Law.sub, Law.mul, hm]
    change _ ≤ (C+b) * (h^(d-1) / γ)
    linarith

end QuantumVDW
