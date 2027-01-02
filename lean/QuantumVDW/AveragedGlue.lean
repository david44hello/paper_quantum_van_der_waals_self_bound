module

public import QuantumVDW.BoardLimit
public import QuantumVDW.PairSupport

/-!
# A pressure bound from an arbitrary law of finite pieces
## version 0.20 — 20261226. Uniform estimates for bounded strengths and chemical potentials. After averaging and letting the ambient cube grow, the only price is the mean number of boundary cells times their face area.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Glue
open Corridor Kac GridCut
variable {d m : ℕ} {g : Gas d} {h γ α μ C : ℝ}

def glued (g : Gas d) (α γ h μ : ℝ) (m : ℕ)
    {Ω : Type} [Fintype Ω] {N : Ω → ℕ} (ψ : ∀ i, Sector g (N i))
    (w : Law Ω) (D : Ω → Finset (Site d)) :=
  sumSeed w D (fun i => one g μ h (ψ i)) +
    mass w D * (∑ k ∈ radiusSet d m, averagePair g α γ h ψ w D k) / 2

theorem averaged_glue (g : Gas d) {M : ℝ} (hM : 0 < M) :
    ∃ W > 0, ∀ α μ : ℝ, 0 < α → α ≤ M → |μ| ≤ M → ∀ γ h : ℝ, 0 < γ → g.r+5 ≤ h → γ*h ≤ 1 →
      BoxRegular g (g.potential α γ) →
      ∃ m : ℕ, 1 ≤ m ∧ 1 ≤ γ*h*m ∧
      (∀ k ∉ radiusSet d m, ∀ n : ℕ, ∀ ψ : Sector g n, ∀ b,
        two ψ (g.potential α γ) h b (b+k) = 0) ∧
      ∀ (Ω : Type) [Fintype Ω] (N : Ω → ℕ) (ψ : ∀ i, Sector g (N i)) (U : Ω → Set (Pt d))
        (w : Law Ω) (D : Ω → Finset (Site d)),
      (∀ i, g.normalized (U i) (ψ i)) → 0 < mass w D →
      glued g α γ h μ m ψ w D ≤ mass w D * h^d * g.p α γ μ +
        W * h^(d-1) * edgeCount w D := by
  obtain ⟨C,hC,H⟩ := expected_bound g hM
  refine ⟨1+C*(radiusSet d 1).card*2,by positivity,?_⟩
  intro α μ hα hu hμ γ h hg hh h1 reg
  have hh' : 0 < h := by linarith [g.short.one_le]
  obtain ⟨m,hm,hmg,hz,hF⟩ := pair_support g α hg hh'
  refine ⟨m,hm,hmg,hz,?_⟩
  intro Ω _ N ψ U w D hp hmD
  let : MeasurableSpace Ω := ⊤
  have : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  have hc : 0 ≤ C * h^(d-1) := by positivity
  have hupp : averageOne g μ h ψ w D + (∑ k ∈ radiusSet d m, averagePair g α γ h ψ w D k) / 2 ≤
      h^d * g.p α γ μ + C * h^(d-1) * seamRate w D := by
    refine row_limit reg hh' hm hc (hF Ω N ψ w D) ?_
    intro t ht
    have hP b : 0 < (distribution w D t).real (cover D b) := by
      rw [prob_cover]
      exact div_pos hmD (size_pos _ _)
    have he := H α μ hα hu hμ γ h hg hh h1 t (Draw D t) (distribution w D t)
      (fun p => N p.1) (wave (D := D) ψ h)
      (fun p => translated (U p.1) (vector h p.2.val)) (cover D)
      (wave_normalized ψ h hp) (reg.1 μ _ (by positivity)) hP
    rw [expected_eq] at he
    exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (seam_bound w D hmD t)) hc))
  have hs := mul_le_mul_of_nonneg_left hupp hmD.le
  rw [averageOne,mul_add,mul_div_cancel₀ _ hmD.ne',seamRate] at hs
  have he : mass w D * (h^d * g.p α γ μ +
      C * h^(d-1) * ((radiusSet d 1).card * (2 * edgeCount w D / mass w D))) =
      mass w D * h^d * g.p α γ μ + C * (radiusSet d 1).card * 2 * h^(d-1) * edgeCount w D := by
    field_simp
  rw [he] at hs
  unfold glued
  linarith [mul_nonneg (show 0 ≤ h^(d-1) by positivity) (edgeCount_nn w D)]

end QuantumVDW.Glue
