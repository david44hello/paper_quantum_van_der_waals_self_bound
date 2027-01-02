module

public import QuantumVDW.FirstPayoff
public import QuantumVDW.FirstBoundary

/-!
# Limiting energy of the first-cover construction
## version 0.20 — 20261226. Uniform estimates for bounded strengths and chemical potentials. Average finite lists first. No infinite tensor product or infinite random family is needed.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Glue
open Kac GridCut Corridor

variable {d t m : ℕ} {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

lemma finiteBM (f : Ω → ℝ) : BM f := by
  refine ⟨measurable_of_finite f, ∑ i, |f i|, fun i => ?_⟩
  exact Finset.single_le_sum (f := fun i => |f i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

variable (P : Measure Ω) [IsProbabilityMeasure P] (S : Cell d t → Set Ω)

abbrev iid (P : Measure Ω) (m : ℕ) := Measure.pi fun _ : Fin m => P

def seam :=
  ∑ b, ∑ c ∈ nearby b, (P.real (S b \ S c) + P.real (S c \ S b)) / P.real (S b)

def pairAverage (A B : Set Ω) (F : Ω → ℝ) (a : ℝ) (u v : Ω → ℝ) :=
  ((∫ x in A ∩ B, F x ∂P) + (∫ x in A \ B, a * u x ∂P) * ((∫ x in B, v x ∂P) / P.real B)
    + (∫ x in B \ A, v x ∂P) * ((∫ x in A, a * u x ∂P) / P.real A)) / P.real (A ∪ B)

def average (p : Cell d t → Ω → ℝ) (F : Cell d t → Cell d t → Ω → ℝ)
    (a : Cell d t → Cell d t → ℝ) (u : Cell d t → Ω → ℝ) :=
  (∑ b, (∫ x in S b, p b x ∂P) / P.real (S b)) +
    (∑ b, ∑ c, pairAverage P (S b) (S c) (F b c) (a b c) (u b) (u c)) / 2

lemma mean_internal (h : ∀ b, 0 < P.real (S b)) (m : ℕ) :
    (∫ X, internal S X ∂(iid P m)) ≤ seam P S := by
  have hi (b c) := (finiteBM ((mismatch (m := m) (S b) (S c)).indicator
    (fun _ => (1:ℝ)))).integrable (iid P m)
  unfold internal seam
  rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ fun c _ => hi b c)]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [integral_finsetSum _ (fun c _ => hi b c)]
  refine Finset.sum_le_sum fun c _ => ?_
  have hb : MeasurableSet (S b) := Set.Finite.measurableSet (Set.toFinite _)
  have hc : MeasurableSet (S c) := Set.Finite.measurableSet (Set.toFinite _)
  unfold iid mismatch
  rw [integral_indicator_one _ (measurableSet_differ hb hc)]
  exact differ_le P hb hc (h b) le_rfl

lemma copy_integral (p : Cell d t → Ω → ℝ) (F : Cell d t → Cell d t → Ω → ℝ)
    (a : Cell d t → Cell d t → ℝ) (u : Cell d t → Ω → ℝ) (m : ℕ) :
    (∫ X, copies S p F a u X ∂(iid P m)) =
      (∑ b, ∫ X, gOne (S b) (p b) X ∂(iid P m)) +
      (∑ b, ∑ c, ∫ X, gTwo (S b) (S c) (F b c)
        (fun x y => a b c * u b x * u c y) X ∂(iid P m)) / 2 := by
  have hi (b) := (finiteBM (gOne (S b) (p b))).integrable (iid P m)
  have hj (b c) := (finiteBM (gTwo (S b) (S c) (F b c)
    (fun x y => a b c * u b x * u c y))).integrable (iid P m)
  have h1 := integrable_finsetSum Finset.univ fun b _ => hi b
  have h2 b := integrable_finsetSum Finset.univ fun c _ => hj b c
  have h3 := integrable_finsetSum Finset.univ fun b _ => h2 b
  unfold copies
  rw [integral_add h1 (h3.div_const 2),integral_div,integral_finsetSum _ (fun b _ => hi b),
    integral_finsetSum _ (fun b _ => h2 b)]
  simp_rw [integral_finsetSum _ (fun c _ => hj _ c)]

lemma copy_limit (p : Cell d t → Ω → ℝ) (F : Cell d t → Cell d t → Ω → ℝ)
    (a : Cell d t → Cell d t → ℝ) (u : Cell d t → Ω → ℝ)
    (h : ∀ b, 0 < P.real (S b)) :
    Tendsto (fun m : ℕ => ∫ X, copies S p F a u X ∂(iid P m)) atTop
      (𝓝 (average P S p F a u)) := by
  have hs (b) : MeasurableSet (S b) := Set.Finite.measurableSet (Set.toFinite _)
  simp_rw [copy_integral,average]
  refine Tendsto.add (tendsto_finsetSum _ (fun b _ =>
    tendsto_mean_gOne P (hs b) (finiteBM (p b)) (h b))) ?_
  refine Tendsto.div_const (tendsto_finsetSum _ fun b _ => tendsto_finsetSum _ fun c _ => ?_) _
  exact tendsto_mean_gTwo P (hs b) (hs c) (finiteBM (F b c))
    (finiteBM (fun i => a b c * u b i)) (finiteBM (u c)) (h b) (h c)

theorem averaged (p : Cell d t → Ω → ℝ) (F : Cell d t → Cell d t → Ω → ℝ)
    (a : Cell d t → Cell d t → ℝ) (u : Cell d t → Ω → ℝ)
    (h : ∀ b, 0 < P.real (S b)) {Q C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ m : ℕ, ∀ X : Fin m → Ω, copies S p F a u X ≤ Q +
      C * ∑ i, ((boundaryCells (zone S X i)).card:ℝ)) :
    average P S p F a u ≤ Q + C * (outside d t + seam P S) := by
  apply le_of_tendsto (copy_limit P S p F a u h)
  refine .of_forall fun m => ?_
  let I := iid P m
  have h1 := (finiteBM (internal S)).integrable I
  have h2 : Integrable (fun X => outside d t + internal S X) I :=
    (integrable_const _).add h1
  have h3 : Integrable (fun X => Q + C * (outside d t + internal S X)) I :=
    (integrable_const _).add (h2.const_mul _)
  refine (integral_mono ((finiteBM _).integrable I) h3 (fun X =>
    (hb m X).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (boundary_cost S X) hc)))).trans ?_
  rw [integral_add (integrable_const _) (h2.const_mul _),integral_const_mul,
    integral_add (integrable_const _) h1]
  simp only [integral_const,probReal_univ,one_smul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mean_internal P S h m)) hc)

variable {Ω' : Type} [Fintype Ω'] [MeasurableSpace Ω'] [MeasurableSingletonClass Ω']

def expected (g : Gas d) (α γ h μ : ℝ) {N : Ω' → ℕ} (ψ : ∀ i, Sector g (N i))
    (P : Measure Ω') (S : Cell d t → Set Ω') :=
  average P S (fun b i => one g μ h (ψ i) (index b))
    (fun b c i => two (ψ i) (g.potential α γ) h (index b) (index c))
    (factor g α γ h) (fun b i => population (ψ i) h (index b))

theorem expected_bound (g : Gas d) {M : ℝ} (hM : 0 < M) :
    ∃ C > 0, ∀ α μ : ℝ, 0 < α → α ≤ M → |μ| ≤ M → ∀ γ h : ℝ, 0 < γ → g.r+5 ≤ h → γ*h ≤ 1 →
      ∀ (t : ℕ) (Ω : Type) [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → ℕ) (ψ : ∀ i, Sector g (N i))
        (U : Ω → Set (Pt d)) (S : Cell d t → Set Ω),
        (∀ i, g.normalized (U i) (ψ i)) → BddAbove (payoffs g (g.potential α γ) μ (t*h)) →
        (∀ b, 0 < P.real (S b)) →
        expected g α γ h μ ψ P S ≤ g.tot (g.potential α γ) μ (t*h) +
          C * h^(d-1) * (outside d t + seam P S) := by
  obtain ⟨C,hC,H⟩ := first_bound g hM
  refine ⟨C,hC,?_⟩
  intro α μ hα hu hμ γ h hg hh h1 t Ω _ _ _ P _ N ψ U S hp hQ hS
  have hh' : 0 < h := by linarith [g.short.one_le]
  exact averaged P S _ _ _ _ hS (by positivity : 0 ≤ C*h^(d-1))
    (fun m X => H α μ hα hu hμ γ h hg hh h1 t m Ω N ψ U S hp hQ X)

end QuantumVDW.Glue
