module

public import QuantumVDW.FirstRegions

/-!
# Payoff of a finite list of independent copies
## version 0.20 — 20261226. Uniform estimates for bounded strengths and chemical potentials. Use the exact ordered energy for pairs from the same copy and the product of mean populations for distinct copies.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Glue
open Kac GridCut Corridor
variable {d t m : ℕ} {Ω : Type*} {g : Gas d} {h R α γ μ : ℝ} {v : Pt d → ℝ}
  {N : Ω → ℕ} {ψ : ∀ i, Sector g (N i)}

def factor (g : Gas d) (α γ h : ℝ) (b c : Cell d t) :=
  α * (coeff false g.J (γ*h) b c / h^d)

def copies (S : Cell d t → Set Ω) (P : Cell d t → Ω → ℝ)
    (F : Cell d t → Cell d t → Ω → ℝ) (a : Cell d t → Cell d t → ℝ)
    (u : Cell d t → Ω → ℝ) (X : Fin m → Ω) :=
  (∑ b, gOne (S b) (P b) X) +
  (∑ b, ∑ c, gTwo (S b) (S c) (F b c) (fun x y => a b c * u b x * u c y) X) / 2

def trials (g : Gas d) (α γ h μ : ℝ) (ψ : ∀ i, Sector g (N i)) (S : Cell d t → Set Ω)
    (X : Fin m → Ω) :=
  copies S (fun b i => one g μ h (ψ i) (index b))
    (fun b c i => two (ψ i) (g.potential α γ) h (index b) (index c))
    (factor g α γ h) (fun b i => population (ψ i) h (index b)) X

open Classical in
lemma bonus_eq (hh : 0 < h) (α γ : ℝ) (ψ : ∀ i, Sector g (N i))
    (S : Cell d t → Set Ω) (X : Fin m → Ω) :
    bonus (t := t) g α γ h (fun i => sharpCount (ψ (X i)) (region h (zone S X i)) h) =
      ∑ b, ∑ c, ∑ i, ∑ j, if i ≠ j ∧ first (S b) X i ∧ first (S c) X j
        then factor g α γ h b c * population (ψ (X i)) h (index b) *
          population (ψ (X j)) h (index c) else 0 := by
  rw [← sum_four]
  unfold bonus
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases he : i = j
  · simp [he]
  rw [ite_eq_left he,between]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [zone_count hh]
  by_cases hb : first (S b) X i <;> by_cases hc : first (S c) X j <;>
    simp [hb,hc,he,factor,mul_assoc]

theorem trials_eq (hh : 0 < h) (hg : 0 < γ) (α μ : ℝ) (hp : ∀ i, Core (ψ i))
    (S : Cell d t → Set Ω) (X : Fin m → Ω) :
    trials g α γ h μ ψ S X =
      (∑ i, sharp g (g.potential α γ) μ (ψ (X i)) (region h (zone S X i))) +
      bonus (t := t) g α γ h (fun i => sharpCount (ψ (X i)) (region h (zone S X i)) h) / 2 := by
  classical
  obtain ⟨_,hv⟩ := g.finite_potential α hg
  simp only [trials,copies,gTwo_split,Finset.sum_add_distrib,
    sharp_zone hh hv (hp _),bonus_eq hh,← Finset.sum_div,gOne]
  rw [add_assoc,← add_div]
  congr 1
  · exact Finset.sum_comm
  refine congrArg (· / (2:ℝ)) ?_
  congr 1
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem first_bound (g : Gas d) {M : ℝ} (hM : 0 < M) :
    ∃ C > 0, ∀ α μ : ℝ, 0 < α → α ≤ M → |μ| ≤ M → ∀ γ h : ℝ, 0 < γ → g.r+5 ≤ h → γ*h ≤ 1 →
      ∀ (t m : ℕ) (Ω : Type) (N : Ω → ℕ) (ψ : ∀ i, Sector g (N i))
        (U : Ω → Set (Pt d)) (S : Cell d t → Set Ω),
        (∀ i, g.normalized (U i) (ψ i)) → BddAbove (payoffs g (g.potential α γ) μ (t*h)) →
        ∀ X : Fin m → Ω, trials g α γ h μ ψ S X ≤ g.tot (g.potential α γ) μ (t*h) +
          C * h^(d-1) * ∑ i, ((boundaryCells (zone S X i)).card:ℝ) := by
  obtain ⟨C,hC,H⟩ := region_glue g hM
  refine ⟨C,hC,?_⟩
  intro α μ hα hu hμ γ h hg hh h1 t m Ω N ψ U S hp hQ X
  have hc i : Core (ψ i) := fun σ => ((hp i).2.1 σ).mono fun _ hx hn => (hx hn).1
  rw [trials_eq (by linarith [g.short.one_le]) hg α μ hc]
  exact H α μ hα hu hμ γ h hg hh h1 t (Fin m) (fun i => N (X i)) (fun i => ψ (X i)) (fun i => U (X i))
    (zone S X) (fun i => hp (X i)) (zone_disjoint S X) (zone_sub S X) hQ

end QuantumVDW.Glue
