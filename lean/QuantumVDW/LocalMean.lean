module

public import QuantumVDW.LocalPrice

/-!
# Lower energy bound for a sharply selected cell
## version 0.10 — 20261226. Comparing to a Dirichlet cell after a slow cut gives an error proportional to the expected number in the original cell.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Corridor
open Slice GridCut Kac
variable {d n : ℕ} {g : Gas d} {ψ : Sector g n} {D E U : Set (Pt d)}
  {α μ r c h m k : ℝ} {w : Mask d}

lemma excess_int (hp : Core ψ) (V c α μ r : ℝ) (σ : Fin (g.spin^n)) (s : Finset (Fin n)) :
    Integrable (excess g V c α μ r ψ σ s) :=
  (localNet_int g.short hp 0 σ s).add ((Packing.integrable_norm_sq ψ σ).const_mul _)

lemma piece_le (hf : w.Fits D E m k) (hp : g.normalized U ψ)
    {V : ℝ} (hd : ∀ n, ∀ χ : Sector g n, g.normalized E χ →
      floorEnergy V c α μ r n ≤ g.energy g.φ χ) (a : Fin n → Bool) :
    (∑ σ, ∫ x, excess g V c α μ r (w.piece ψ a) σ (fiber a true) x) ≤ 0 := by
  let s := fiber a true
  let φ := w.piece ψ a
  have h0 := w.groups hp a
  have hs (σ) : ∀ᵐ x, φ.val σ x ≠ 0 → ∀ i, x (left (frame s) i) ∈ E := by
    refine .of_forall fun x hn i => ?_
    have hw : w.weight a x ≠ 0 := by simpa using left_ne_zero_of_mul hn
    exact Mask.kept_mem hf hw (left_mem _ _)
  have h1 := subsystem_charge g.short (frame s) (restricts_fiber h0 true) hs (hd _)
  have hi (σ) : Integrable (localNet g g.φ 0 φ σ s) := localNet_int g.short h0.1 0 σ s
  have hj (σ) := (Packing.integrable_norm_sq φ σ).const_mul (floorEnergy V c α μ r s.card)
  change (∑ σ, ∫ x, excess g V c α μ r φ σ s x) ≤ _
  simp only [excess,integral_add (hi _) (hj _),integral_const_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [localNet_total g.short (show Core φ from h0.1),share,zero_mul,zero_mul,zero_sub,energyOn]
  change -( (∑ σ, ∫ z, Slice.charge g g.φ φ (left (frame s)) σ z) +
    g.bottom g.φ s.card * φ.mass) + floorEnergy V c α μ r s.card * φ.mass ≤ 0
  unfold φ
  linarith

def cellExcess (g : Gas d) (h c α μ r : ℝ) (ψ : Sector g n) (b : Site d) :=
  ∑ σ, ∫ x, excess g (h^d) c α μ r ψ σ (occupants h b x) x

lemma masked_cell (data : SelfBoundData g α μ r) (hc : 0 < c) (hμ : c ≤ -μ)
    (hd : Dirichlet g α μ r c) (hh : g.r < h) (b : Site d)
    (hf : w.Fits (box h b) (deep (box h b) g.r) m k) (hp : g.normalized U ψ) :
    cellExcess g h c α μ r ψ b ≤ tax g (h^d) c α m w.bound * population ψ h b := by
  have hR := zero_le_one.trans g.short.one_le
  have h0 : 0 < h := hR.trans_lt hh
  have hρ := (scalarBasic _ _ (ground_reference g data.temp) _ _ _ _
    data.nondegenerate.toKinkWith).2.1
  have hdir (l) (χ : Sector g l) (hχ : g.normalized (deep (box h b) g.r) χ) :
      floorEnergy (h^d) c α μ r l ≤ g.energy g.φ χ := by
    have hy := normalized_mono (normalized_shift hχ (-(Glue.vector h b))) (deep_cube hR)
    have he := hd _ (sub_pos.mpr hh) l _ hy
    rwa [sub_add_cancel,energy_shift] at he
  let L := tax g (h^d) c α m w.bound
  let F := fun a σ => excess g (h^d) c α μ r (w.piece ψ a) σ (fiber a true)
  have hcore : Core ψ := fun σ => (hp.2.1 σ).mono fun _ hx hn => (hx hn).1
  have hi a σ : Integrable (F a σ) := excess_int (w.groups hp a).1 _ _ _ _ _ σ _
  have hj := Tensor.integrable_bm ψ (Glue.number_bm h b)
  have he (σ) : (∫ x, excess g (h^d) c α μ r ψ σ (occupants h b x) x) ≤
      (∑ a, ∫ x, F a σ x) + L * ∫ x, number h b x * ‖ψ.val σ x‖^2 := by
    have h1 := integrable_finsetSum Finset.univ (fun a _ => hi a σ)
    have h2 := (hj σ).const_mul L
    have h3 := integrate_selection (measurable_box h b) (excess_int hcore (h^d) c α μ r σ)
    rw [← integral_finsetSum _ (fun a _ => hi a σ),← integral_const_mul,← integral_add h1 h2]
    refine integral_mono_ae h3 (h1.add h2) ?_
    filter_upwards [hcore σ] with x hx
    exact local_point hf data.repulsive data.strength hc hμ hρ.le (by positivity) ψ σ x hx
  have ht := Finset.sum_le_sum (s := Finset.univ) fun σ _ => he σ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at ht
  refine ht.trans (add_le_of_nonpos_left ?_)
  exact Finset.sum_nonpos fun a _ => piece_le hf hp hdir a

end QuantumVDW.Corridor
