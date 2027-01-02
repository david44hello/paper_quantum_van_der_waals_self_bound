module

public import QuantumVDW.MeanPayment

/-!
# Most particles of a low-energy state are in dense cells
## version 0.10 — 20261226. First fix a sufficiently small dimensionless mesh, then let the range grow. The bound is uniform in the ambient volume.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Wide
open GridCut Kac Truncate

variable {d n t : ℕ} {g : Gas d} {α γ μ r h c B : ℝ}

theorem mesh_error (g : Gas d) (α B : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ h : ℝ in atTop, ∀ γ : ℝ, γ*h*h = δ → error g α B h γ ≤ ξ := by
  have ht : Tendsto (fun δ => total true g.J δ) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa only [total,g.unit_mass] using step_limit g.long true
  have hf := ((((ht.sub_const 1).abs).const_mul (α/2)).mul_const (closePacking d))
  rw [sub_self,abs_zero,mul_zero,zero_mul] at hf
  filter_upwards [hf.eventually_lt_const hξ] with δ hδ
  have hm := ((((((ratio_limit g).const_mul (total true g.J δ)).sub_const 1).abs).const_mul
    (α/2)).mul_const (closePacking d))
  have hu : Tendsto (fun h : ℝ => d*(3*B^2)/h^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))
  have he := hm.add (hu.const_mul g.K)
  rw [mul_one,mul_zero,add_zero] at he
  filter_upwards [he.eventually_le_const hδ] with h hh γ hg
  simpa only [error,loss,factor,hg,ratio] using hh

def observed {m : ℕ} (ψ : Wave d n t) (a : Fin n → Cell d m) (h : ℝ) :=
  ∑ σ, ∫ x, cut h h a x ^ 2 * ‖ψ.val σ x‖ ^ 2

lemma weight_eq {ψ : Sector g n} (hp : g.normalized (cube d (t*(h*h))) ψ)
    (hh : 1 ≤ h) (ht : 1 ≤ t) {D : ℝ}
    (hw : ∀ a : Fin n → Cell d t, Multiplier (cut h h a) 1 D) (a : Fin n → Cell d t) :
    (law hp hh ht hw).weight a = observed ψ a h := by
  simp only [law,Wave.mass,mulSmooth,norm_sq_mul,observed]

theorem most_particles (data : SelfBoundData g α μ r) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ ξ > 0, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ h : ℝ in atTop,
      ∀ γ > 0, γ*h*h = δ → ∀ x : ℝ, |x-μ| ≤ ξ →
      ∀ t : ℕ, 1 ≤ t → ∀ n, ∀ ψ : Sector g n, g.normalized (cube d (t*(h*h))) ψ →
        g.energy (g.potential α γ) ψ - x*n ≤ ξ*n →
        ∃ w : Law (Fin n → Cell d t), (∀ a, w.weight a = observed ψ a h) ∧
          w.mean (thinMass g r ε h) ≤ η * n := by
  have hr := (scalarBasic _ _ (ground_reference g data.temp) _ _ _ _ data.nondegenerate.toKinkWith).2.1
  obtain ⟨c,hc,hl⟩ := local_bound data
  obtain ⟨B,hB,hb⟩ := exists_window_bound
  let k := c * min 1 (ε^2 / r)
  have hk : 0 < k := mul_pos hc (lt_min one_pos (by positivity))
  let ξ := k * η / 3
  have hξ : 0 < ξ := by unfold ξ; positivity
  refine ⟨ξ,hξ,?_⟩
  filter_upwards [mesh_error g α B hξ,Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with δ hδ hd
  filter_upwards [hδ,eventually_ge_atTop 1] with h he hh γ hγ h1 x hx t ht n ψ hp hu
  have h0 := zero_lt_one.trans_le hh
  let hw : ∀ a : Fin n → Cell d t, Multiplier (cut h h a) 1 (h⁻¹ * (n * (d * B))) :=
    multiplier h0 ht hh hB (hb t h)
  let w := law hp hh ht hw
  refine ⟨w,weight_eq hp hh ht hw,?_⟩
  have hc' : k * w.mean (thinMass g r ε h) ≤
      g.energy (g.potential α γ) ψ - μ*n + error g α B h γ * n := by
    rw [← Law.mul]
    exact (w.mono fun a => thin_payment g h0 hc data.strength hγ (h1.trans_le hd.2)
      hε hr a).trans (mean_payment data hl hγ hh ht (hb t h) hp hw)
  have hx' := mul_le_mul_of_nonneg_right (abs_le.mp hx).2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have he' := mul_le_mul_of_nonneg_right (he γ h1) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  apply le_of_mul_le_mul_left _ hk
  change k * w.mean _ ≤ _
  have hid : 3*ξ = k*η := by unfold ξ; ring
  linarith [congrArg (fun v => v * (n:ℝ)) hid]

end QuantumVDW.Wide
