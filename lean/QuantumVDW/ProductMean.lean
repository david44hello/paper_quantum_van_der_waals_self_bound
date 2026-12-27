module

public import QuantumVDW.CanonicalProduct
public import QuantumVDW.SplitEnergy
public import QuantumVDW.GlueCopies

/-!
# Particle counts in the independent product
## version 0.10 — 20261226. Integrals of separated observables factor before symmetrization, and one-body expectations add after symmetrization.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Tensor
open Slice Glue

variable {d n m : ℕ} {g : Gas d} {A B : Set (Pt d)} {ψ : Sector g n} {χ : Sector g m}
  {R : ℝ}

def site (f : Pt d → ℝ) (x : Position d n) := ∑ i, f (x i)

def observed (ψ : Sector g n) (f : Pt d → ℝ) := meanPotential ψ (site f)

lemma site_bm {f : Pt d → ℝ} (hf : BM f) : BM (site f : Position d n → ℝ) :=
  BM.sum _ fun i _ => hf.comp (measurable_pi_apply i)

lemma integrable_bm (ψ : Sector g n) {f : Position d n → ℝ} (hf : BM f) :
    finitePotential ψ f := by
  intro σ
  obtain ⟨C,hC⟩ := hf.bdd
  have hi := integrable_sq (ψ.square σ)
  refine (hi.const_mul C).mono' (hf.meas.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  exact .of_forall fun x => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖ψ.val σ x‖)]
    exact mul_le_mul_of_nonneg_right (hC x) (sq_nonneg _)

def avg (ψ : Sector g n) (χ : Sector g m) (F : Position d (n+m) → ℝ) :=
  ∑ τ, ∫ x, F x * ‖prodVal g ψ χ τ x‖^2

def finiteAvg (ψ : Sector g n) (χ : Sector g m) (F : Position d (n+m) → ℝ) : Prop :=
  ∀ τ, Integrable fun x => F x * ‖prodVal g ψ χ τ x‖^2

def outer (f : Position d n → ℝ) (h : Position d m → ℝ) (x : Position d (n+m)) :=
  f (x ∘ Fin.castAdd m) * h (x ∘ Fin.natAdd n)

lemma finite_outer {f : Position d n → ℝ} {h : Position d m → ℝ}
    (hf : finitePotential ψ f) (hh : finitePotential χ h) :
    finiteAvg ψ χ (outer f h) := by
  intro τ
  refine (integrable_split (hf (spinIndex g n (τ ∘ Fin.castAdd m)))
    (hh (spinIndex g m (τ ∘ Fin.natAdd n)))).congr (.of_forall fun x => ?_)
  simp only [outer,prodVal,norm_mul,mul_pow]
  ring

lemma avg_outer (ψ : Sector g n) (χ : Sector g m) (f : Position d n → ℝ)
    (h : Position d m → ℝ) :
    avg ψ χ (outer f h) = meanPotential ψ f * meanPotential χ h := by
  unfold avg meanPotential
  rw [← sum_spins]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← integral_split (fun x => f x * ‖ψ.val _ x‖^2) (fun x => h x * ‖χ.val _ x‖^2)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [outer,prodVal,norm_mul,mul_pow]
  ring

lemma finite_one (ψ : Sector g n) : finitePotential ψ (fun _ => 1) :=
  integrable_bm ψ (BM.const 1)

lemma mean_one (ψ : Sector g n) : meanPotential ψ (fun _ => 1) = ψ.mass := by
  simp only [meanPotential,Wave.mass,one_mul]

lemma avg_add {F H : Position d (n+m) → ℝ} (hf : finiteAvg ψ χ F) (hh : finiteAvg ψ χ H) :
    finiteAvg ψ χ (fun x => F x + H x) ∧
    avg ψ χ (fun x => F x + H x) = avg ψ χ F + avg ψ χ H := by
  constructor
  · intro τ
    simp only [add_mul]
    exact (hf τ).add (hh τ)
  · unfold avg
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ _ => by
      simp only [add_mul]
      exact integral_add (hf τ) (hh τ)

lemma avg_merged {f : Position d n → ℝ} {h : Position d m → ℝ}
    (hp : g.normalized A ψ) (hc : g.normalized B χ)
    (hf : finitePotential ψ f) (hh : finitePotential χ h) :
    let F := fun x : Position d (n+m) => f (x ∘ Fin.castAdd m) + h (x ∘ Fin.natAdd n)
    finiteAvg ψ χ F ∧ avg ψ χ F = meanPotential ψ f + meanPotential χ h := by
  have he := avg_add (finite_outer hf (finite_one χ)) (finite_outer (finite_one ψ) hh)
  rw [avg_outer,avg_outer,mean_one,mean_one,hp.1,hc.1,mul_one,one_mul] at he
  simpa only [outer,mul_one,one_mul] using he

lemma observed_product (hR : 1 ≤ R) (hAB : Canonical.Apart A B R)
    (hp : g.normalized A ψ) (hc : g.normalized B χ) {f : Pt d → ℝ} (hf : BM f) :
    observed (product g ψ χ) f = observed ψ f + observed χ f := by
  have he := avg_merged hp hc (integrable_bm ψ (site_bm hf)) (integrable_bm χ (site_bm hf))
  have hsite : (site f : Position d (n+m) → ℝ) = fun x =>
      site f (x ∘ Fin.castAdd m) + site f (x ∘ Fin.natAdd n) := by
    funext x
    exact Fin.sum_univ_add _
  dsimp only at he
  rw [← hsite] at he
  have hperm (p : Equiv.Perm (Fin (n+m))) (x : Position d (n+m)) :
      site f (x ∘ p) = site f x := Equiv.sum_comp p (fun i => f (x i))
  exact (weighted_product (disjoint_closure hR hAB) hp hc (site f) hperm he.1).trans he.2

lemma avg_sub {F H : Position d (n+m) → ℝ} (hf : finiteAvg ψ χ F) (hh : finiteAvg ψ χ H) :
    finiteAvg ψ χ (fun x => F x - H x) ∧
    avg ψ χ (fun x => F x - H x) = avg ψ χ F - avg ψ χ H := by
  constructor
  · intro τ
    simp only [sub_mul]
    exact (hf τ).sub (hh τ)
  · unfold avg
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun τ _ => by
      simp only [sub_mul]
      exact integral_sub (hf τ) (hh τ)

lemma avg_sum {ι : Type*} [Fintype ι] {F : ι → Position d (n+m) → ℝ}
    (h : ∀ i, finiteAvg ψ χ (F i)) :
    finiteAvg ψ χ (fun x => ∑ i, F i x) ∧
    avg ψ χ (fun x => ∑ i, F i x) = ∑ i, avg ψ χ (F i) := by
  constructor
  · intro τ
    simp only [Finset.sum_mul]
    exact integrable_finsetSum _ fun i _ => h i τ
  · unfold avg
    rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Finset.sum_mul]
    exact integral_finsetSum _ fun i _ => h i τ

lemma avg_const_mul {F : Position d (n+m) → ℝ} (c : ℝ) (hf : finiteAvg ψ χ F) :
    finiteAvg ψ χ (fun x => c * F x) ∧ avg ψ χ (fun x => c * F x) = c * avg ψ χ F := by
  constructor
  · intro τ
    simp only [mul_assoc]
    exact (hf τ).const_mul _
  · simp only [avg,mul_assoc,integral_const_mul,Finset.mul_sum]

end QuantumVDW.Tensor
