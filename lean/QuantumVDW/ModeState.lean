module

public import QuantumVDW.ModeEntropy
public import QuantumVDW.GridAmplitude
public import QuantumVDW.ReferenceCell

/-!
# The cell label is a one-particle isometry
## version 0.10 — 20261226. The full vector has one component per assignment, so orthogonality is preserved before any trace.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace QuantumVDW.Kac
open Truncate GridCut

variable {d n t : ℕ} {g : Gas d} {h D : ℝ}

lemma overlap_sum {Z : Type} [Fintype Z] {w : Z → Position d n → ℝ}
    (hw : ∀ z, Multiplier (w z) 1 D) (hs : ∀ x, ∑ z, w z x ^ 2 = 1)
    (ψ χ : Sector g n) :
    ∑ z, (mulSmooth ψ (hw z)).overlap (mulSmooth χ (hw z)) = ψ.overlap χ := by
  unfold Wave.overlap
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hi (z) : Integrable (fun x => conj ((mulSmooth ψ (hw z)).val σ x) *
      (mulSmooth χ (hw z)).val σ x) :=
    ((mulSmooth ψ (hw z)).square σ).star.integrable_mul ((mulSmooth χ (hw z)).square σ)
  rw [← integral_finsetSum _ (fun z _ => hi z)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have he (z) :
      conj ((mulSmooth ψ (hw z)).val σ x) * (mulSmooth χ (hw z)).val σ x =
        ((w z x ^ 2 : ℝ) : ℂ) * (conj (ψ.val σ x) * χ.val σ x) := by
    simp only [mulSmooth,map_mul,Complex.conj_ofReal,Complex.ofReal_pow]
    ring
  simp only [he,← Finset.sum_mul,← Complex.ofReal_sum, hs,Complex.ofReal_one,one_mul]

def origin (h : ℝ) (z : Cell d t) : Pt d := fun j => (z j).val * h - 1
def site (h : ℝ) (z : Cell d t) := translated (cube d (h+3)) (origin h z)

lemma fits_site {z : Cell d t} {x : Pt d} (hx : Fits h z x) : x ∈ site h z := by
  intro j _
  simp only [Pi.sub_apply,origin,mem_Ioo]
  constructor <;> linarith [(hx j).1,(hx j).2]

lemma site_shift (h : ℝ) (z : Cell d t) :
    translated (site h z) (-origin h z) ⊆ cube d (h+3) := by
  intro x hx
  change x - -origin h z - origin h z ∈ cube d (h+3) at hx
  simpa using hx

lemma mask_relabel (h : ℝ) (a : Fin n → Cell d t) (x : Position d n)
    (π : Equiv.Perm (Fin n)) : mask h (a ∘ π) (x ∘ π) = mask h a x :=
  Equiv.prod_comp π (fun i => boxWeight h (a i) (x i))

def colored (u : Canonical g (cube d (t*h)) n) (ht : 1 ≤ t) (hh : 1 ≤ h)
    (hw : ∀ a : Fin n → Cell d t, Multiplier (mask h a) 1 D) :
    Modes.State g n (site (t := t) h) where
  Index := u.Index
  p := u.p
  nonneg := u.nonneg
  trace := u.trace
  vec i a := mulSmooth (u.wave i) (hw a)
  mass i := (Localization.sum_mass hw (mask_sq ht hh) _).trans (u.unit i).1
  orth i j hn := (overlap_sum (g := g) hw (mask_sq ht hh) _ _).trans (u.orth i j hn)
  supp := by
    intro i a σ
    filter_upwards [(u.unit i).2.1 σ] with x hx hne
    have hm : mask h a x ≠ 0 := by simpa using left_ne_zero_of_mul hne
    obtain ⟨hs,hc⟩ := hx (right_ne_zero_of_mul hne)
    exact ⟨fun j => fits_site (mask_fits hc hm j),fun j k hjk _ => hs j k hjk⟩
  symm := by
    intro i a π σ
    filter_upwards [(u.unit i).2.2 π σ] with x hx
    simp only [mulSmooth,mask_relabel,hx]
    ring

lemma site_floor (lim : Published.ThermalLimit g) (ref : Published.ThermalReference g)
    {α : ℝ} (hα : 0 ≤ α) (μ : ℝ) (hh : 1 ≤ h) (z : Cell d t) (u : Canonical g (site h z) n) :
    u.payoff g.φ 0 ≤ -floorEnergy g h α μ n := by
  let w := u.shift (-origin h z)
  have hb := canonical_bound ref lim hα μ (by linarith : 0 < h+3) (w.mono (site_shift h z))
  change w.payoff g.φ μ + _ ≤ _ at hb
  unfold w at hb
  rw [Canonical.shift_payoff, ← zero_add μ, Canonical.change_mu,zero_add] at hb
  unfold floorEnergy room
  linarith

lemma site_count (h : ℝ) (z : Cell d t) {ψ : Sector g n} (hψ : g.normalized (site h z) ψ) :
    n ≤ packingCount d (h+3) :=
  Packing.particles_le_packingCount (normalized_mono
    (normalized_shift hψ (-origin h z)) (site_shift h z))

end QuantumVDW.Kac
