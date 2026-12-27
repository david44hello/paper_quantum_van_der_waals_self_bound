module

public import QuantumVDW.Binding
public import QuantumVDW.Endpoints

/-! # At zero temperature the dense-phase estimate alone gives the jump -/

@[expose] public section

open Set Filter Topology

namespace QuantumVDW

theorem jump_of_dense {a : ℝ → EReal} {p : ℝ → ℝ → ℝ} {R μ α r : ℝ}
    (had : Admissible a R) (hk : NondegKink a α μ 0 r)
    (conv : ∀ γ > 0, ConvexOn ℝ univ (p γ)) (hn : ∀ γ > 0, ∀ x, 0 ≤ p γ x)
    (ha : ∀ δ > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ x : ℝ, |x - μ| ≤ 1 → |p γ x - pv a α x| ≤ δ)
    (hd : DensePhase p μ r) : FixedJump p μ r := by
  intro ε hε
  obtain ⟨-, hr, -, -⟩ := scalarBasic _ _ had _ _ _ _ hk.toKinkWith
  let e := min ε (r/4)
  have he : 0 < e := lt_min hε (by positivity)
  have heε : e ≤ ε := min_le_left _ _
  have her : e ≤ r/4 := min_le_right _ _
  obtain ⟨τ,hτ,γ₁,hγ₁,hD⟩ := hd (e/2) (by positivity)
  obtain ⟨t₀, ht₀, hep⟩ := Endpoints.endpoint_slopes_self had hk e he
  let t := min (min τ t₀) (min ε (1/2))
  have ht : 0 < t := by unfold t; positivity
  have h1 : t ≤ τ := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : t ≤ t₀ := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : t ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : t ≤ 1/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ, hδ, hsl⟩ := hep t ht h2
  obtain ⟨γ₂,hγ₂,hA⟩ := ha δ hδ
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hγ' => ?_⟩
  obtain ⟨ha₁,ha₂⟩ := le_min_iff.mp hγ'
  have hp := conv γ hγ
  obtain ⟨hm1,hm2,hp1,hp2⟩ := hsl _ hp (fun x hx => hA γ hγ ha₂ x (by linarith))
  have gap : ∀ x ∈ Ioo (μ-t) (μ+t), ∀ m, HasDerivAt (p γ) m x → m ∉ Icc (0+e) (r-e) := by
    intro x hx m hm hm'
    rcases (hn γ hγ x).eq_or_lt with hz | hz
    · have hmin : IsLocalMin (p γ) x :=
        (show IsMinOn (p γ) univ x from fun y _ => hz.ge.trans (hn γ hγ y)).isLocalMin univ_mem
      have h0 := hmin.hasDerivAt_eq_zero hm
      linarith [hm'.1]
    · have hbound := hD γ hγ ha₁ x (abs_le.mpr
        ⟨by linarith [hx.1], by linarith [hx.2]⟩) hz m hm
      linarith [hm'.2]
  obtain ⟨z,hz,hl,hu,hj⟩ := Pressure.gap_jump hp (by linarith : μ-t ≤ μ+t)
    (by linarith : 0+e < r-e) ((Pressure.lr hp _).trans hm2) (hp1.trans (Pressure.lr hp _)) gap
  refine ⟨z, _, _, abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩, hj, ?_, ?_⟩
  · have h := hm1.trans (Pressure.monoL hp hz.1)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have h := (Pressure.monoR hp hz.2).trans hp2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end QuantumVDW
