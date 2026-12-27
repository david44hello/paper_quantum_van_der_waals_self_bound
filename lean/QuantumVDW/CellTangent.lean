module

public import QuantumVDW.SplitAssembly
public import QuantumVDW.Payment

/-!
# Reference energy in a single cell
## version 0.10 — 20261226. The negative chemical potential absorbs the linear part of the error from removing particles at a boundary. The remaining error scales with the original count.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Corridor
open Wide

variable {d n : ℕ} {g : Gas d} {V c α μ r x y m : ℝ}

def floorEnergy (V c α μ r x : ℝ) :=
  μ * x + α / (2*V) * x^2 + localCost V c r x

lemma pay_increase (hr : 0 ≤ r) (hy : 0 ≤ y) (hx : y ≤ x) :
    pay r x ≤ pay r y + (1 + 2*x)*(x-y) := by
  unfold pay
  rw [← min_add_add_right]
  refine le_min ((min_le_left _ _).trans ?_) ((min_le_right _ _).trans ?_)
  · nlinarith
  · nlinarith [mul_nonneg hr (sub_nonneg.mpr hx),sq_nonneg (x-y)]

lemma floor_increase (hv : 0 < V) (ha : 0 < α) (hr : 0 ≤ r) (hc : 0 < c)
    (hμ : c ≤ -μ) (hy : 0 ≤ y) (hx : y ≤ x) (hm : x-y ≤ m) :
    floorEnergy V c α μ r x ≤ floorEnergy V c α μ r y + (α+2*c) * (m/V) * x := by
  have h0 := hy.trans hx
  have hd := sub_nonneg.mpr hx
  have he := pay_increase hr (div_nonneg hy hv.le) (div_le_div_of_nonneg_right hx hv.le)
  have hf := mul_le_mul_of_nonneg_left he (mul_pos hc hv).le
  have hg : c * V * ((1 + 2*(x/V))*(x/V-y/V)) =
      c * (x-y) + 2*c * ((x-y)/V)*x := by field_simp
  rw [mul_add,hg] at hf
  have hb : α/(2*V)*x^2 ≤ α/(2*V)*y^2 + α*((x-y)/V)*x := by
    field_simp
    linarith [sq_nonneg (x-y)]
  have hu : (α+2*c) * ((x-y)/V) * x ≤ (α+2*c) * (m/V) * x := by
    gcongr
  unfold floorEnergy localCost
  linarith [mul_le_mul_of_nonneg_right hμ hd]

def Dirichlet (g : Gas d) (α μ r c : ℝ) : Prop :=
  ∀ L > 0, ∀ n, ∀ ψ : Sector g n, g.normalized (cube d L) ψ →
    floorEnergy ((L+g.r)^d) c α μ r n ≤ g.energy g.φ ψ

theorem cell_floor (data : SelfBoundData g α μ r) :
    ∃ c > 0, c ≤ -μ ∧ Dirichlet g α μ r c := by
  obtain ⟨C,hC,hq⟩ := data.nondegenerate.quad
  have hμ := data.negative
  have hα := data.strength
  let c := min (-μ/2) (C * min 1 (-μ/α))
  have hc : 0 < c := lt_min (by linarith)
    (mul_pos hC (lt_min one_pos (div_pos (neg_pos.mpr hμ) hα)))
  refine ⟨c,hc,(min_le_left _ _).trans (by linarith),?_⟩
  intro L hL n ψ hp
  let V := (L+g.r)^d
  have hv : 0 < V := by unfold V; have := g.short.one_le; positivity
  let ρ := (n:ℝ) / V
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have th : Published.ThermalReference g := fun h => False.elim (data.temp.not_gt h)
  have lim : Published.ThermalLimit g := fun h => False.elim (data.temp.not_gt h)
  have hz := ratio_pressure_zero (ground_reference g data.temp)
    (show MinimumRatio g.reference α μ from data.minimum)
  have hb := Canonical.quadratic lim th hL (Canonical.pure hp) hq
  dsimp only at hb
  rw [Canonical.pure_payoff,hz,zero_mul,zero_sub,neg_neg,sub_zero,sub_zero] at hb
  have he : V * (μ*ρ + α/2 * ρ^2) = μ * n + α / (2 * V) * (n:ℝ)^2 := by
    unfold ρ
    field_simp
  have h1 : μ*ρ + α/2 * ρ^2 + C * min (ρ^2) ((ρ-r)^2) ≤ g.energy g.φ ψ / V := by
    rw [le_div_iff₀' hv,mul_add,he]
    exact hb
  have h2 := penalty_scalar hα hμ hρ (div_nonneg (energy_positive data hp) hv.le) hC h1
  rw [le_div_iff₀' hv,mul_add,he] at h2
  change _ + V * (c * pay r ρ) ≤ _ at h2
  change _ + c * V * pay r ρ ≤ _
  rwa [mul_comm c,mul_assoc V]

lemma deep_cube {b : Site d} {h : ℝ} (hR : 0 ≤ g.r) :
    translated (deep (Kac.box h b) g.r) (-(Glue.vector h b)) ⊆ cube d (h-g.r) := by
  intro x hx j _
  let y := x - -(Glue.vector h b)
  have hy : y ∈ deep (Kac.box h b) g.r := hx
  obtain ⟨h1,h2⟩ := deep_sub _ hR hy j (mem_univ _)
  change g.r < Metric.infDist y (Kac.box h b)ᶜ at hy
  have he (a : ℝ) (ha : a ∉ Ico (h*b j) (h*b j+h)) : g.r < |y j - a| := by
    let z := Function.update y j a
    have hz : z ∈ (Kac.box h b)ᶜ := fun hz => ha (by simpa [z] using hz j (mem_univ _))
    refine (hy.trans_le (Metric.infDist_le_dist_of_mem hz)).trans_le ?_
    rw [dist_eq_norm_sub]
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_
    by_cases hij : i = j
    · simp [z,hij]
    · simp [z,hij]
  have hu := he (h*b j+h) (by simp)
  have hlt : 0 < x j := by
    by_contra! hn
    have h0 : y j = h*b j := by
      have h3 : y j = x j + h*b j := by simp [y,Glue.vector]
      linarith
    have hr := g.short.one_le
    have hf := he (h*b j - (g.r+1)/2) (fun h => by linarith [h.1])
    rw [h0,abs_of_nonneg (by linarith)] at hf
    linarith
  rw [abs_of_nonpos (by linarith)] at hu
  have h3 : y j = x j + h*b j := by simp [y,Glue.vector]
  exact ⟨hlt,by linarith⟩

end QuantumVDW.Corridor
