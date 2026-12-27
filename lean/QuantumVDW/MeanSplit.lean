module

public import QuantumVDW.FluxVariance

/-!
# Splitting estimate before charging the walls
## version 0.10 — 20261226. The domain and its complement may depend on the outcome. The two remaining charges are the number outside and the variance at the cut.
-/

@[expose] public section
open Filter Topology Set MeasureTheory
noncomputable section
namespace QuantumVDW.Corridor
open Kac Slice Glue Packing

variable {d n : ℕ} {g : Gas d} {ψ : Sector g n} {D T : Finset (Site d)}
  {α γ h μ r x c ε : ℝ}

lemma error_cap (g : Gas d) (ha : 0 < α) (hg : 0 < γ) (hh : 1 ≤ h) (hl : γ*h ≤ 1) :
    outerError g α γ h ≤ α * oscillation g (γ*h) * Glue.capacity d := by
  have hp := zero_lt_one.trans_le hh
  have hd := mul_pos hg hp
  have ho : 0 ≤ oscillation g (γ*h) :=
    sub_nonneg.mpr (integral_mono (step_int g.long hd hl false) (step_int g.long hd hl true)
      (step_le g hd))
  have hb : cellCount d h ≤ Glue.capacity d * h^d :=
    by simpa [Glue.capacity,cap] using cells_cap hh d 0
  unfold outerError
  refine (mul_le_mul_of_nonneg_left hb (show 0 ≤ α*(oscillation g (γ*h) / h^d) by positivity)).trans_eq ?_
  field_simp

lemma choose_scales (data : SelfBoundData g α μ r) (he : 0 < ε) :
    ∃ δ₀ > 0, ∀ γ h : ℝ, 0 < γ → 1 ≤ h → γ*h ≤ δ₀ →
    ∀ x : ℝ, |x-μ| ≤ ε → ε+(x-μ)+outerError g α γ h ≤ 3*ε ∧ γ*h ≤ 1 := by
  have ht : Tendsto (fun δ => α * oscillation g δ * Glue.capacity d) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((oscillation_limit g).const_mul α).mul_const (Glue.capacity d)
  obtain ⟨δ,hδ,hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (ht.eventually (gt_mem_nhds he))
  refine ⟨min δ 1,lt_min hδ one_pos,?_⟩
  intro γ h hg hh h1 x hx
  obtain ⟨hδ',h2⟩ := le_min_iff.mp h1
  have h0 := zero_lt_one.trans_le hh
  have hc : α * oscillation g (γ*h) * Glue.capacity d < ε := hu ⟨mul_pos hg h0,hδ'⟩
  exact ⟨by linarith [error_cap g data.strength hg hh h2,(abs_le.mp hx).2],h2⟩

def outsideNumber (ψ : Sector g n) (h : ℝ) (T : Finset (Site d)) :=
  ∑ b ∈ T, population ψ h b

lemma split_one (data : SelfBoundData g α μ r) (hg : 0 < γ) (hh : 0 < h) (h1 : γ*h ≤ 1)
    (hp : g.normalized (region h (D ∪ T)) ψ) (hd : Disjoint D T)
    (hl : ∀ b ∈ T, cellExcess g h c α μ r ψ b ≤ ε * population ψ h b)
    (he : ε+(x-μ)+outerError g α γ h ≤ 3*ε) :
    x*n - g.energy (g.potential α γ) ψ + discard g α γ h r c ψ T ≤
      sharp g (g.potential α γ) x ψ (region h D) + 3*ε*outsideNumber ψ h T +
      flux g α γ h D (second ψ h) / 2 := by
  obtain ⟨_,hv⟩ := g.finite_potential α hg
  have hn : 0 ≤ outsideNumber ψ h T := Finset.sum_nonneg fun b _ => (pop_range hh hp b).1
  exact ((add_le_add (full_le_sharp hv hp x) le_rfl).trans
    (outside_cost data hg hh h1 hp x hd hl)).trans
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right he hn))
      (cross_le data.strength hg hh hd ψ))

def border (g : Gas d) (α γ h r : ℝ) (ψ : Sector g n) (D : Finset (Site d)) :=
  flux g α γ h D (variance ψ h (r*h^d))

def netPayment (g : Gas d) (α γ h r c ε : ℝ) (ψ : Sector g n) (D T : Finset (Site d)) :=
  discard g α γ h r c ψ T - 3*ε * outsideNumber ψ h T - border g α γ h r ψ D / 2

theorem mean_split (data : SelfBoundData g α μ r)
    (hg : 0 < γ) (hh : 0 < h) (h1 : γ*h ≤ 1)
    {Ω : Type} [Fintype Ω] (w : Law Ω) {ψ : Ω → Sector g n} {D T : Ω → Finset (Site d)}
    (hp : ∀ i, g.normalized (region h (D i ∪ T i)) (ψ i)) (hd : ∀ i, Disjoint (D i) (T i))
    (hl : ∀ i, ∀ b ∈ T i, cellExcess g h c α μ r (ψ i) b ≤ ε * population (ψ i) h b)
    (he : ε+(x-μ)+outerError g α γ h ≤ 3*ε) :
    -corrected g α γ h x r ψ w D +
      (w.mean fun i => netPayment g α γ h r c ε (ψ i) (D i) (T i)) ≤
        (w.mean fun i => g.energy (g.potential α γ) (ψ i)) - x*n := by
  have hs := w.mono fun i => split_one data hg hh h1 (hp i) (hd i) (hl i) he
  have hm (f : Ω → ℝ) : w.mean (fun i => f i / 2) = w.mean f / 2 := by
    simp only [Law.mean,Finset.sum_div,mul_div_assoc]
  rw [Law.add,Law.sub,Law.constant,Law.add,Law.add,Law.mul,hm,flux_variance hp α γ h r] at hs
  unfold corrected seed netPayment border
  rw [Law.sub,Law.sub,Law.mul,hm]
  linarith

end QuantumVDW.Corridor
