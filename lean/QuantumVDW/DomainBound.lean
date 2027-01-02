module

public import QuantumVDW.DomainComparison
public import QuantumVDW.FiniteSurface

/-!
# A joint bound for the surface term and pressure
## version 0.10 — 20261226. Apply the domain comparison only at low excess energy, then take the infimum over bounded trials.
-/

@[expose] public section
open Set Filter Topology
noncomputable section
namespace QuantumVDW.Domains
open Torus

variable {d n : ℕ} {g : Gas d} {α μ r γ l q C c x E p a δ s : ℝ}

def coefficient (d : ℕ) (s q C c δ : ℝ) := min s (c/2 * price d q C * δ)

lemma coefficient_pos (d : ℕ) (hs : 0 < s) (hq : 0 < q) (hC : 0 < C) (hc : 0 < c)
    (hδ : 0 < δ) : 0 < coefficient d s q C c δ :=
  lt_min hs (mul_pos (mul_pos (half_pos hc) (price_pos d hq hC)) hδ)

lemma trial_bound (hd : 2 ≤ d) (hn : 0 < n) (hγ : 0 < γ) (hl : 0 < l)
    (hδ : 0 < δ) (hl' : δ ≤ γ*l) (ha : 0 < a) (hs : 0 < s)
    (hq : 0 < q) (hC : 0 < C) (hc : 0 < c) (hp : 0 ≤ p)
    (h : E ≤ s*n → Compared d n l a q C c E p) :
    coefficient d s q C c δ * surfaceScale d γ n ≤ E + n/a * p := by
  have hk := coefficient_pos d hs hq hC hc hδ
  by_cases hsmall : E ≤ s*n
  · refine le_trans ?_ (comparison hd hn hl ha hq hC hc hp (h hsmall))
    calc _ ≤ (c/2 * price d q C * δ) * ((n:ℝ)^power d / γ) :=
            mul_le_mul (min_le_right _ _) (min_le_right _ _)
              (by positivity)
              (mul_pos (mul_pos (half_pos hc) (price_pos d hq hC)) hδ).le
      _ = c/2 * (price d q C * (δ/γ) * (n:ℝ)^power d) := by ring
      _ ≤ _ := by
        have h1 := price_pos d hq hC
        have h2 := (div_le_iff₀' hγ).mpr hl'
        gcongr
  · refine le_trans (mul_le_mul (min_le_left s _) (min_le_left (n:ℝ) _)
      (by unfold surfaceScale; positivity) hs.le) ?_
    exact (le_of_not_ge hsmall).trans (le_add_of_nonneg_right (by positivity))

def Joint (g : Gas d) (α μ r : ℝ) : Prop :=
  ∀ ε > 0, ε < r → ∃ τ > 0, ∃ k > 0, ∃ b > 0, ∃ γ₀ > 0,
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ x : ℝ, |x-μ| ≤ τ →
      ∀ n : ℕ, b ≤ γ^d * n →
        k * surfaceScale d γ n ≤ g.E α γ n - x*n + n/(r-ε) * g.p α γ x

theorem joint (data : SelfBoundData g α μ r) (H : Construction g α μ r) : Joint g α μ r := by
  intro ε hε hεr
  obtain ⟨τ,hτ,δ,hδ,s,hs,q,hq,C,hC,c,hc,b,hb,γ₀,hγ₀,h⟩ := H ε hε hεr
  refine ⟨τ,hτ,_,coefficient_pos d hs hq hC hc hδ,b,hb,γ₀,hγ₀,fun γ hγ hg x hx n hn => ?_⟩
  obtain ⟨l,hl,hl',hh⟩ := h γ hγ hg
  have hn0 : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at hn
    exact hb.not_ge hn
  have hp : 0 ≤ g.p α γ x := (ground_pressure_limit g data.temp α hγ).nonneg x
  obtain ⟨_,hu⟩ := g.finite_potential α hγ
  apply le_of_forall_pos_le_add
  intro η hη
  obtain ⟨L,hL,ψ,hψ,he⟩ := cube_core (strict_trials g) (bounded_approximation g hu) n η hη
  have ht := trial_bound g.dim hn0 hγ hl hδ hl' (sub_pos.mpr hεr) hs hq hC hc hp
    (hh x hx n hn L hL ψ hψ)
  change g.energy (g.potential α γ) ψ < g.E α γ n + η at he
  linarith

theorem tail (data : SelfBoundData g α μ r) (H : Joint g α μ r) : TailSurface g α := by
  have hr := (scalarBasic _ _ (ground_reference g data.temp) _ _ _ _ data.nondegenerate.toKinkWith).2.1
  obtain ⟨τ,hτ,k,hk,b,hb,γ₁,hγ₁,h1⟩ := H (r/2) (half_pos hr) (half_lt_self hr)
  obtain ⟨γ₂,hγ₂,h2⟩ := theorem_1_3c data _ hτ
  refine ⟨b,hb,k,hk,min γ₁ γ₂,lt_min hγ₁ hγ₂,fun γ hγ hg z hz n _ hn => ?_⟩
  obtain ⟨z',hz',-,he,-,hl⟩ := h2 γ hγ (le_min_iff.mp hg).2
  have hh := tendsto_nhds_unique hz hl
  subst z'
  have ht := h1 γ hγ (le_min_iff.mp hg).1 z hz' n hn
  rwa [(he z).mpr le_rfl,mul_zero,add_zero] at ht

end QuantumVDW.Domains
