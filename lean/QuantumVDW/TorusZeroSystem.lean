module

public import QuantumVDW.TorusSystem
public import QuantumVDW.TorusBlockApprox
public import QuantumVDW.RegionGlue
public import QuantumVDW.CellReference
public import QuantumVDW.Results

/-!
# Unconditional Zero-Temperature `TorMeasuredSystem` (`g.T = 0`)
## version 0.10 — 20261226. Constructs `TorMeasuredSystem` with `S = 0` unconditionally when `g.T = 0` using `Corridor.Mask`, `Corridor.single_strip`, 1D-ring pigeonhole for orthant boundary counts, piecewise-translation torus shifts on deep orthant domains, and `Canonical.symmetric_gain` with `wrapPot`.
-/

@[expose] public section
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff Convolution
noncomputable section

namespace QuantumVDW.TwoPhase
open Torus Glue Corridor Kac GridCut Packing Truncate Slice _root_.QuantumVDW.Localization

variable {d ν n : ℕ}

/-! ## Step 1: Uniform `RowBound` for `wrapPot` -/

lemma wrapPot_rowBound (g : Gas d) {β γ L : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    RowBound (wrapPot g β γ L)
      (siteBound d g.short.finiteRange.choose g.r +
        β * (3 : ℝ) ^ d * g.long.bounded.choose * (2 * (d : ℝ) + 4) ^ d) := by
  let Bφ := g.short.finiteRange.choose
  have hBφ := g.short.finiteRange.choose_spec
  let BJ := g.long.bounded.choose
  have hBJ := g.long.bounded.choose_spec
  have hBJ_nn : 0 ≤ BJ := (g.long.nonneg 0).trans (hBJ 0)
  have hrow_φ : RowBound g.φ (siteBound d Bφ g.r) := row_bound hBφ
  intro N x hx i s hi
  have hsplit : |∑ j ∈ s, wrapPot g β γ L (x i - x j)| ≤
      |∑ j ∈ s, g.φ (x i - x j)| +
      β * γ ^ d * ∑ k ∈ radiusSet d 1, ∑ j ∈ s, g.J (γ • ((x i - x j) + fun a => (k a : ℝ) * L)) := by
    have hsum_eq : ∑ j ∈ s, wrapPot g β γ L (x i - x j) =
        (∑ j ∈ s, g.φ (x i - x j)) - β * γ ^ d * ∑ j ∈ s, wrapJ g γ L (x i - x j) := by
      simp only [wrapPot, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_eq]
    have h1 := abs_sub (∑ j ∈ s, g.φ (x i - x j)) (β * γ ^ d * ∑ j ∈ s, wrapJ g γ L (x i - x j))
    have hnn : 0 ≤ β * γ ^ d * ∑ j ∈ s, wrapJ g γ L (x i - x j) :=
      mul_nonneg (mul_nonneg hβ (pow_nonneg hγ.le d)) (Finset.sum_nonneg fun j _ => wrapJ_nonneg g γ L _)
    rw [abs_of_nonneg hnn] at h1
    refine h1.trans_eq ?_
    congr 2; unfold wrapJ; exact Finset.sum_comm
  have hk_bd (k : Site d) :
      γ ^ d * ∑ j ∈ s, g.J (γ • ((x i - x j) + fun a => (k a : ℝ) * L)) ≤
        BJ * (2 * (d : ℝ) + 4) ^ d := by
    let hit := s.filter fun j =>
      ∀ a : Fin d, |γ * ((x i a - x j a) + (k a : ℝ) * L)| ≤ 1
    have hsum_hit : ∑ j ∈ s, g.J (γ • ((x i - x j) + fun a => (k a : ℝ) * L)) =
        ∑ j ∈ hit, g.J (γ • ((x i - x j) + fun a => (k a : ℝ) * L)) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
      apply g.long.support
      intro hmem; apply hnot
      refine Finset.mem_filter.mpr ⟨hj, fun a => abs_le.mpr ?_⟩
      simpa only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] using mem_Icc.mp (hmem a (mem_univ a))
    have hrect : (hit.card : ℝ) ≤ (((d : ℝ) + 1) * (2 / γ) + 2) ^ d := by
      let v : Pt d := fun a => x i a + (k a : ℝ) * L - 1 / γ
      let side : Pt d := fun _ => 2 / γ
      have hloc : ∀ j ∈ hit, ∀ a : Fin d, v a ≤ x j a ∧ x j a ≤ v a + side a := by
        intro j hj a
        have ha := abs_le.mp ((Finset.mem_filter.mp hj).2 a)
        have h1 : -(1 / γ) ≤ (x i a - x j a) + (k a : ℝ) * L := by
          rw [← neg_div, div_le_iff₀' hγ]; linarith
        have h2 : (x i a - x j a) + (k a : ℝ) * L ≤ 1 / γ := by
          rw [le_div_iff₀' hγ]; linarith
        have h2γ : 2 / γ = 1 / γ + 1 / γ := by ring
        unfold v side; constructor <;> linarith
      have hcr := card_le_rectangle hx hit v (fun _ => by change 0 ≤ 2 / γ; positivity) hloc
      simpa only [side, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hcr
    have hscale : γ ^ d * (hit.card : ℝ) ≤ (2 * (d : ℝ) + 4) ^ d := by
      calc γ ^ d * (hit.card : ℝ)
          ≤ γ ^ d * (((d : ℝ) + 1) * (2 / γ) + 2) ^ d := mul_le_mul_of_nonneg_left hrect (by positivity)
        _ = (γ * (((d : ℝ) + 1) * (2 / γ) + 2)) ^ d := (mul_pow ..).symm
        _ ≤ (2 * (d : ℝ) + 4) ^ d := by
            refine pow_le_pow_left₀ (by positivity) ?_ d
            have heq : γ * (((d : ℝ) + 1) * (2 / γ) + 2) = 2 * ((d : ℝ) + 1) + 2 * γ := by field_simp [hγ.ne']
            rw [heq]; linarith
    rw [hsum_hit]
    calc γ ^ d * ∑ j ∈ hit, g.J (γ • ((x i - x j) + fun a => (k a : ℝ) * L))
        ≤ γ ^ d * ∑ _j ∈ hit, BJ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hBJ _) (by positivity)
      _ = BJ * (γ ^ d * (hit.card : ℝ)) := by simp; ring
      _ ≤ BJ * (2 * (d : ℝ) + 4) ^ d := mul_le_mul_of_nonneg_left hscale hBJ_nn
  have hrad_card : (radiusSet d 1).card = 3 ^ d := by
    simp [radiusSet, Pi.card_Icc, Int.card_Icc]
  have hsum_J : β * γ ^ d * ∑ k ∈ radiusSet d 1, ∑ j ∈ s, g.J (γ • ((x i - x j) + fun a => (k a : ℝ) * L)) ≤
      β * (3 : ℝ) ^ d * BJ * (2 * (d : ℝ) + 4) ^ d := by
    rw [mul_assoc β (γ ^ d), Finset.mul_sum]
    calc β * ∑ k ∈ radiusSet d 1, γ ^ d * ∑ j ∈ s, g.J (γ • ((x i - x j) + fun a => (k a : ℝ) * L))
        ≤ β * ∑ _k ∈ radiusSet d 1, BJ * (2 * (d : ℝ) + 4) ^ d :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hk_bd k) hβ
      _ = β * ((radiusSet d 1).card : ℝ) * BJ * (2 * (d : ℝ) + 4) ^ d := by simp; ring
      _ = _ := by rw [hrad_card, Nat.cast_pow]; norm_num
  linarith [hsplit, hrow_φ N x hx i s hi, hsum_J]

/-! ## Step 2: Connecting `Corridor.sharp` to `blockKin`, `number`, and `links` -/

lemma sharp_eq_block_sum [NeZero ν] {g : Gas d} {v : Pt d → ℝ} {R h μ : ℝ}
    (hv : IsShortForce v R) (hh : 0 < h) (ψ : Sector g n) (hcore : Core ψ) (S : Finset (Block d ν)) :
    sharp g v μ ψ (region h (S.image torLift)) =
      μ * (∑ b ∈ S, Slice.meanPotential ψ (number h (torLift b))) -
      (∑ b ∈ S, blockKin g h ψ b) +
      (1 / 2) * (∑ b ∈ S, ∑ c ∈ S, Slice.meanPotential ψ (links v h (torLift b) (torLift c))) := by
  classical
  have hinj : Function.Injective (torLift (d := d) (ν := ν)) := fun b₁ b₂ heq => funext fun a => by
    have ha := congrFun heq a; simp only [torLift, Nat.cast_inj] at ha; exact (ZMod.val_injective ν) ha
  rw [Corridor.sharp_eq hh hv hcore μ (S.image torLift),
    Finset.sum_image (fun b₁ _ b₂ _ heq => hinj heq),
    Finset.sum_image (fun b₁ _ b₂ _ heq => hinj heq)]
  simp_rw [Finset.sum_image (fun b₁ _ b₂ _ heq => hinj heq)]
  have hone (b : Block d ν) : one g μ h ψ (torLift b) =
      μ * Slice.meanPotential ψ (number h (torLift b)) - blockKin g h ψ b := by
    unfold one freePart Slice.meanPotential blockKin
    have hσ (σ) : ∫ x, (∑ i ∈ occupants h (torLift b) x, (μ * ‖ψ.val σ x‖ ^ 2 - g.K * ∑ a, ‖ψ.grad σ i a x‖ ^ 2)) =
        μ * (∫ x, number h (torLift b) x * ‖ψ.val σ x‖ ^ 2) -
        g.K * ∑ j : Fin n, ∑ a : Fin d, ∫ x in {y : Position d n | y j ∈ box h (torLift b)}, ‖ψ.grad σ j a x‖ ^ 2 := by
      have hpt (x : Position d n) :
          (∑ i ∈ occupants h (torLift b) x, (μ * ‖ψ.val σ x‖ ^ 2 - g.K * ∑ a, ‖ψ.grad σ i a x‖ ^ 2)) =
          μ * (number h (torLift b) x * ‖ψ.val σ x‖ ^ 2) -
          g.K * ∑ j : Fin n, ∑ a : Fin d,
            {y : Position d n | y j ∈ box h (torLift b)}.indicator (fun y => ‖ψ.grad σ j a y‖ ^ 2) x := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        have h1 : ((occupants h (torLift b) x).card : ℝ) * (μ * ‖ψ.val σ x‖ ^ 2) =
            μ * (number h (torLift b) x * ‖ψ.val σ x‖ ^ 2) := by unfold number; ring
        have h2 : ∑ i ∈ occupants h (torLift b) x, ∑ a : Fin d, ‖ψ.grad σ i a x‖ ^ 2 =
            ∑ j : Fin n, ∑ a : Fin d,
              {y : Position d n | y j ∈ box h (torLift b)}.indicator (fun y => ‖ψ.grad σ j a y‖ ^ 2) x := by
          rw [show occupants h (torLift b) x = Finset.univ.filter (fun j => x j ∈ box h (torLift b)) from rfl,
            Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : x j ∈ box h (torLift b) <;> simp [hj]
        rw [h1, h2]
      simp_rw [hpt]
      have hint_ind (j : Fin n) (a : Fin d) :
          Integrable ({y : Position d n | y j ∈ box h (torLift b)}.indicator (fun y => ‖ψ.grad σ j a y‖ ^ 2)) :=
        ((ψ.gradSquare σ j a).norm.integrable_sq).indicator ((measurable_box h (torLift b)).preimage (measurable_pi_apply j))
      have hI1 : Integrable (fun x => μ * (number h (torLift b) x * ‖ψ.val σ x‖ ^ 2)) :=
        (Tensor.integrable_bm ψ (number_bm h (torLift b)) σ).const_mul μ
      have hI2 : Integrable (fun x => g.K * ∑ j : Fin n, ∑ a : Fin d,
          {y : Position d n | y j ∈ box h (torLift b)}.indicator (fun y => ‖ψ.grad σ j a y‖ ^ 2) x) :=
        (integrable_finsetSum Finset.univ fun j _ => integrable_finsetSum Finset.univ fun a _ => hint_ind j a).const_mul g.K
      rw [integral_sub hI1 hI2, integral_const_mul, integral_const_mul,
        integral_finsetSum Finset.univ fun j _ => integrable_finsetSum Finset.univ fun a _ => hint_ind j a]
      congr 2; refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum Finset.univ fun a _ => hint_ind j a]
      refine Finset.sum_congr rfl fun a _ =>
        MeasureTheory.integral_indicator ((measurable_box h (torLift b)).preimage (measurable_pi_apply j))
    simp_rw [hσ, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp_rw [hone, Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold two; ring

/-! ## Step 3: Single-block zero-temperature bound (`single_block_zero`) -/

lemma normalized_mulSmooth_symm {g : Gas d} {U : Set (Pt d)} {ψ : Sector g n} {P : Position d n → ℝ} {D : ℝ}
    (hψ : g.normalized U ψ) (hD : 0 ≤ D) (hP : Outcome P D)
    (hsym : ∀ (π : Equiv.Perm (Fin n)) x, P (x ∘ π) = P x)
    (hmass : 0 < (Truncate.mulSmooth ψ (hP.multiplier hD)).mass) :
    g.normalized U (Localization.normalize (Truncate.mulSmooth ψ (hP.multiplier hD))) := by
  let φ := Truncate.mulSmooth ψ (hP.multiplier hD)
  refine ⟨Localization.mass_normalize hmass, fun σ => ?_, fun π σ => ?_⟩
  · filter_upwards [hψ.2.1 σ] with x hx hne
    have hne' : ψ.val σ x ≠ 0 := by
      intro h0; apply hne
      simp [Localization.normalize, Truncate.scale, Truncate.mulSmooth, h0]
    exact hx hne'
  · filter_upwards [hψ.2.2 π σ] with x hx
    simp only [Localization.normalize, Truncate.scale, Truncate.mulSmooth, hsym π x, hx]
    ring

lemma single_block_zero [NeZero ν] {g : Gas d} (hT : g.T = 0) {h D : ℝ} (hh : g.r + 5 ≤ h)
    {Z : Type*} [Fintype Z] (u : Canonical g (cube d ((ν : ℝ) * h)) n)
    (Q : Z → Position d n → ℝ) (hD : 0 ≤ D) (hQ : ∀ z, Outcome (Q z) D)
    (hQsym : ∀ z (π : Equiv.Perm (Fin n)) y, Q z (y ∘ π) = Q z y)
    {B_p : ℝ} (hB : ProfileBound B_p) :
    let C_single := (siteBound d g.short.finiteRange.choose g.r + g.K * slopeCost d B_p + 1) * cellPrice d g.r
    ∀ z, 0 < measProb u Q z → ∀ b : Block d ν,
      ∀ (c_floor : ℕ → ℝ) (Lc : ℝ), 0 ≤ Lc →
        (∀ k, ∀ w : Canonical g (cube d h) k, w.payoff g.φ 0 ≤ -c_floor k) →
        (∀ k₁ k₂ : ℕ, |c_floor k₁ - c_floor k₂| ≤ Lc * |(k₁ : ℝ) - k₂|) →
        -measKin u hD hQ z b - measPhi u Q z b / 2 ≤
          -measMean u Q z (fun y => c_floor (occupants h (torLift b) y).card) +
            C_single * (1 + Lc) * h ^ (d - 1) := by
  intro C_single z hz b c_floor Lc hLc hcf_pay hcf_lip
  have hr0 : 0 ≤ g.r := zero_le_one.trans g.short.one_le
  have hh0 : 0 < h := by linarith
  have hBφ := g.short.finiteRange.choose_spec
  have hrow_φ : RowBound g.φ (siteBound d g.short.finiteRange.choose g.r) := row_bound hBφ
  have hCφ_nn : 0 ≤ siteBound d g.short.finiteRange.choose g.r := siteBound_nonneg d _ g.r
  let m_b : ℝ := cellPrice d g.r * h ^ (d - 1)
  let k_b : ℝ := m_b * slopeCost d B_p
  let w : Mask d := Corridor.mask hB (box h (torLift b)) g.r
  have hfits : w.Fits (box h (torLift b)) (deep (box h (torLift b)) g.r) m_b k_b :=
    mask_fits hB hr0 (measurable_box h (torLift b)) (single_strip g.dim hr0 hh (torLift b))
  -- Pure-wave bound for any normalized φ on cube d (ν * h):
  have hpure (φ : Sector g n) (hφ : g.normalized (cube d ((ν : ℝ) * h)) φ) :
      sharp g g.φ 0 φ (box h (torLift b)) ≤
        -Slice.meanPotential φ (fun y => c_floor (occupants h (torLift b) y).card) +
          C_single * (1 + Lc) * h ^ (d - 1) := by
    have he := Mask.energy hfits g.short hφ hCφ_nn hrow_φ 0
    rw [abs_zero, zero_add] at he
    -- Bound each piece w.piece φ a by -c_floor (fiber a true).card * mass!
    have hdir (k : ℕ) (χ : Sector g k) (hχ : g.normalized (deep (box h (torLift b)) g.r) χ) :
        c_floor k ≤ g.energy g.φ χ := by
      have hsh := normalized_mono (normalized_shift hχ (-(Glue.vector h (torLift b)))) (deep_cube hr0)
      have hsub : cube d (h - g.r) ⊆ cube d h := fun y hy a _ =>
        ⟨(hy a (mem_univ _)).1, (hy a (mem_univ _)).2.trans_le (by linarith)⟩
      have hsh' := normalized_mono hsh hsub
      have hp := hcf_pay k (Canonical.pure hsh')
      rw [Canonical.pure_payoff, zero_mul, zero_sub, energy_shift] at hp
      linarith
    have hpiece_le (a : Fin n → Bool) :
        Kac.share g g.φ 0 (w.piece φ a) (left (frame (fiber a true))) ≤
          -c_floor (fiber a true).card * (w.piece φ a).mass := by
      let s := fiber a true
      let ψa := w.piece φ a
      have h0 := w.groups hφ a
      have hs (σ) : ∀ᵐ x, ψa.val σ x ≠ 0 → ∀ i, x (left (frame s) i) ∈ deep (box h (torLift b)) g.r := by
        refine .of_forall fun x hn i => ?_
        have hw : w.weight a x ≠ 0 := by simpa using left_ne_zero_of_mul hn
        exact Mask.kept_mem hfits hw (left_mem _ _)
      have hsub := subsystem_charge g.short (frame s) (restricts_fiber h0 true) hs (hdir _)
      unfold Kac.share energyOn
      simp only [zero_mul, zero_sub]
      linarith
    have hpay_le : w.payoff g g.φ 0 φ ≤
        -Slice.meanPotential φ (fun y => c_floor (occupants h (torLift b) y).card) + Lc * m_b := by
      unfold Mask.payoff
      have h1 : ∑ a, Kac.share g g.φ 0 (w.piece φ a) (left (frame (fiber a true))) ≤
          ∑ a, (-c_floor (fiber a true).card) * (w.piece φ a).mass :=
        Finset.sum_le_sum fun a _ => hpiece_le a
      have h2 : ∑ a, (-c_floor (fiber a true).card) * (w.piece φ a).mass ≤
          -Slice.meanPotential φ (fun y => c_floor (occupants h (torLift b) y).card) + Lc * m_b := by
        -- Pointwise in y: ∑ a, (-c_floor |fiber a true|) * ‖w.piece φ a y‖^2 ≤ (-c_floor |occ y| + Lc * m_b) * ‖φ y‖^2!
        have hbm_cf : BM (fun y : Position d n => c_floor (occupants h (torLift b) y).card) := by
          refine ⟨?_, |c_floor 0| + Lc * (n : ℝ), fun y => ?_⟩
          · have heq : (fun y : Position d n => c_floor (occupants h (torLift b) y).card) =
                fun y => ∑ k ∈ Finset.range (n + 1), if (occupants h (torLift b) y).card = k then c_floor k else 0 := by
              funext y; rw [Finset.sum_eq_single (occupants h (torLift b) y).card]
              · simp
              · intro k _ hk; simp [Ne.symm hk]
              · intro hn; exfalso; apply hn; rw [Finset.mem_range]
                have : (occupants h (torLift b) y).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n); omega
            rw [heq]
            refine Finset.measurable_sum _ fun k _ => Measurable.ite ?_ measurable_const measurable_const
            have hset : {y : Position d n | (occupants h (torLift b) y).card = k} =
                number (n := n) h (torLift b) ⁻¹' {(k : ℝ)} := by ext y; simp [number]
            rw [hset]; exact (number_bm h (torLift b)).meas (measurableSet_singleton _)
          · have hlip := hcf_lip (occupants h (torLift b) y).card 0
            simp only [Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at hlip
            have htri := abs_sub_le (c_floor (occupants h (torLift b) y).card) (c_floor 0) 0
            rw [sub_zero, sub_zero] at htri
            have hcard : ((occupants h (torLift b) y).card : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
            have := mul_le_mul_of_nonneg_left hcard hLc; linarith
        have hsum_eq : ∑ a, (-c_floor (fiber a true).card) * (w.piece φ a).mass =
            ∑ σ, ∫ y, (∑ a, (-c_floor (fiber a true).card) * ‖(w.piece φ a).val σ y‖ ^ 2) := by
          unfold Wave.mass
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp_rw [← integral_const_mul]
          rw [← integral_finsetSum _ fun a _ => (Packing.integrable_norm_sq (w.piece φ a) σ).const_mul _]
        rw [hsum_eq]
        have hrhs_eq : -Slice.meanPotential φ (fun y => c_floor (occupants h (torLift b) y).card) + Lc * m_b =
            ∑ σ, ∫ y, (-c_floor (occupants h (torLift b) y).card + Lc * m_b) * ‖φ.val σ y‖ ^ 2 := by
          unfold Slice.meanPotential
          have h1' (σ) : ∫ y, (-c_floor (occupants h (torLift b) y).card + Lc * m_b) * ‖φ.val σ y‖ ^ 2 =
              -(∫ y, c_floor (occupants h (torLift b) y).card * ‖φ.val σ y‖ ^ 2) +
              (Lc * m_b) * ∫ y, ‖φ.val σ y‖ ^ 2 := by
            have heq : (fun y => (-c_floor (occupants h (torLift b) y).card + Lc * m_b) * ‖φ.val σ y‖ ^ 2) =
                fun y => -(c_floor (occupants h (torLift b) y).card * ‖φ.val σ y‖ ^ 2) +
                  (Lc * m_b) * ‖φ.val σ y‖ ^ 2 := by funext y; ring
            have h1n : Integrable (fun y => -(c_floor (occupants h (torLift b) y).card * ‖φ.val σ y‖ ^ 2)) :=
              (Tensor.integrable_bm φ hbm_cf σ).neg
            rw [heq, integral_add h1n ((Packing.integrable_norm_sq φ σ).const_mul _),
              integral_neg, integral_const_mul]
          simp_rw [h1', Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
          have hm : ∑ σ, ∫ y, ‖φ.val σ y‖ ^ 2 = 1 := hφ.1
          rw [hm, mul_one]
        rw [hrhs_eq]
        refine Finset.sum_le_sum fun σ _ => integral_mono_ae
          (integrable_finsetSum _ fun a _ => (Packing.integrable_norm_sq (w.piece φ a) σ).const_mul _)
          (Tensor.integrable_bm φ (hbm_cf.neg.add (BM.const (Lc * m_b))) σ) ?_
        filter_upwards [hφ.2.1 σ] with y hy
        by_cases h0 : φ.val σ y = 0
        · simp [w, Mask.piece, Truncate.mulSmooth, h0]
        · have hsep := (hy h0).1
          rw [← w.norm_sum φ σ y, Finset.mul_sum]
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases ha0 : (w.piece φ a).val σ y = 0
          · simp [ha0]
          · have hw : w.weight a y ≠ 0 := by simpa using left_ne_zero_of_mul ha0
            have hfew := Mask.fewer hfits hw hsep
            have hsub := Mask.subset hfits hw
            have hcard_le : ((fiber a true).card : ℝ) ≤ ((occupants h (torLift b) y).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
            have hlip := (abs_le.mp (hcf_lip (occupants h (torLift b) y).card (fiber a true).card)).2
            rw [abs_of_nonneg (sub_nonneg.mpr hcard_le)] at hlip
            have hdiff : c_floor (occupants h (torLift b) y).card - c_floor (fiber a true).card ≤ Lc * m_b :=
              hlip.trans (mul_le_mul_of_nonneg_left hfew hLc)
            exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      exact h1.trans h2
    have hC_ge : siteBound d g.short.finiteRange.choose g.r * m_b + g.K * k_b + Lc * m_b ≤
        C_single * (1 + Lc) * h ^ (d - 1) := by
      unfold C_single m_b k_b
      have hcp_nn : 0 ≤ cellPrice d g.r * h ^ (d - 1) := by unfold cellPrice facePrice; positivity
      have hsc_nn : 0 ≤ g.K * slopeCost d B_p := by unfold slopeCost; have := g.kinetic_pos; positivity
      nlinarith [mul_nonneg hCφ_nn hLc, mul_nonneg hsc_nn hLc, hcp_nn]
    linarith [he, hpay_le, hC_ge]
  -- Now average hpure over i : u.Index!
  rw [← mul_le_mul_iff_left₀ hz]
  have hkin_sum : measProb u Q z * measKin u hD hQ z b =
      ∑ i, u.p i * blockKin g h (Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD)) b := by
    unfold measKin; rw [← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul]
  have hphi_sum : measProb u Q z * (measPhi u Q z b / 2) =
      -(1 / 2) * ∑ i, u.p i * Slice.meanPotential (Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD))
        (links g.φ h (torLift b) (torLift b)) := by
    unfold measPhi measMean Slice.meanPotential
    have h1 : measProb u Q z * (-((measProb u Q z)⁻¹ * ∑ i, u.p i * ∑ σ,
        ∫ y, (Q z y * links g.φ h (torLift b) (torLift b) y) * ‖(u.wave i).val σ y‖ ^ 2) / 2) =
        -(1 / 2) * ∑ i, u.p i * ∑ σ,
          ∫ y, links g.φ h (torLift b) (torLift b) y * ‖(Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD)).val σ y‖ ^ 2 := by
      have hc : measProb u Q z * (measProb u Q z)⁻¹ = 1 := mul_inv_cancel₀ hz.ne'
      have hnorm (i : u.Index) (σ) (y : Position d n) :
          (Q z y * links g.φ h (torLift b) (torLift b) y) * ‖(u.wave i).val σ y‖ ^ 2 =
          links g.φ h (torLift b) (torLift b) y * ‖(Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD)).val σ y‖ ^ 2 := by
        simp only [Truncate.mulSmooth, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt ((hQ z).nonneg y)]; ring
      simp_rw [hnorm]
      calc measProb u Q z * (-((measProb u Q z)⁻¹ * ∑ i, u.p i * ∑ σ,
            ∫ y, links g.φ h (torLift b) (torLift b) y * ‖(Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD)).val σ y‖ ^ 2) / 2)
          = -(1 / 2) * (measProb u Q z * (measProb u Q z)⁻¹) * ∑ i, u.p i * ∑ σ,
              ∫ y, links g.φ h (torLift b) (torLift b) y * ‖(Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD)).val σ y‖ ^ 2 := by ring
        _ = _ := by rw [hc, mul_one]
    exact h1
  have hcf_sum : measProb u Q z * measMean u Q z (fun y => c_floor (occupants h (torLift b) y).card) =
      ∑ i, u.p i * Slice.meanPotential (Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD))
        (fun y => c_floor (occupants h (torLift b) y).card) := by
    unfold measMean Slice.meanPotential
    rw [← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul]
    refine Finset.sum_congr rfl fun i _ => congrArg (u.p i * ·) (Finset.sum_congr rfl fun σ _ =>
      integral_congr_ae (.of_forall fun y => by
        simp only [Truncate.mulSmooth, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt ((hQ z).nonneg y)]; ring))
  have hprob_eq : measProb u Q z =
      ∑ i, u.p i * (Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD)).mass := by
    unfold measProb Slice.meanPotential Wave.mass
    refine Finset.sum_congr rfl fun i _ => congrArg (u.p i * ·) (Finset.sum_congr rfl fun σ _ =>
      integral_congr_ae (.of_forall fun y => by
        simp only [Truncate.mulSmooth, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt ((hQ z).nonneg y)]))
  have hterm_i (i : u.Index) :
      -blockKin g h (Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD)) b +
        (1 / 2) * Slice.meanPotential (Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD))
          (links g.φ h (torLift b) (torLift b)) ≤
      -Slice.meanPotential (Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD))
        (fun y => c_floor (occupants h (torLift b) y).card) +
        C_single * (1 + Lc) * h ^ (d - 1) * (Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD)).mass := by
    let ψi := Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD)
    rcases (Localization.mass_nonneg ψi).eq_or_lt with hm0 | hmp
    · have hval0 (σ) : ∀ᵐ y, ψi.val σ y = 0 := Localization.val_ae_zero hm0.symm σ
      have hgrad0 (σ) (j) (a) : ∀ᵐ y, ψi.grad σ j a y = 0 := Localization.grad_ae_zero ψi (hval0 σ) j a
      have hbk0 : blockKin g h ψi b = 0 := by
        unfold blockKin; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ =>
          Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ => ?_)
        refine setIntegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [hgrad0 σ j a] with y hy _; simp [hy]
      have hmp0 (f : Position d n → ℝ) : Slice.meanPotential ψi f = 0 := by
        unfold Slice.meanPotential; refine Finset.sum_eq_zero fun σ _ => integral_eq_zero_of_ae ?_
        filter_upwards [hval0 σ] with y hy; simp [hy]
      rw [hbk0, hmp0, hmp0, ← hm0]; simp
    · let φ := Localization.normalize ψi
      have hφ_norm := normalized_mulSmooth_symm (u.unit i) hD (hQ z) (hQsym z) hmp
      have hcore : Core φ := fun σ => (hφ_norm.2.1 σ).mono fun _ hy hne => (hy hne).1
      have hsh := sharp_eq_block_sum (μ := 0) g.short hh0 φ hcore {b}
      simp only [Finset.image_singleton, region, Finset.mem_singleton, iUnion_iUnion_eq_left,
        Finset.sum_singleton, zero_mul, zero_sub] at hsh
      have hscale_kin : blockKin g h ψi b = ψi.mass * blockKin g h φ b := by
        unfold blockKin φ Localization.normalize Truncate.scale Truncate.mulSmooth
        rw [mul_left_comm]; congr 1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [← integral_const_mul]; refine setIntegral_congr_ae ((measurable_box h (torLift b)).preimage (measurable_pi_apply j)) (.of_forall fun y _ => ?_)
        dsimp only
        have hfc : fderiv ℝ (fun _ : Position d n => (Real.sqrt ψi.mass)⁻¹) y (dir j a) = 0 := by
          rw [fderiv_const_apply]; rfl
        rw [hfc, Complex.ofReal_zero, zero_mul, add_zero]
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
          mul_pow, inv_pow, Real.sq_sqrt hmp.le]
        field_simp [hmp.ne']
      have hscale_mp (f : Position d n → ℝ) : Slice.meanPotential ψi f = ψi.mass * Slice.meanPotential φ f := by
        unfold Slice.meanPotential φ Localization.normalize Truncate.scale Truncate.mulSmooth
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun y => ?_)
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
          mul_pow, inv_pow, Real.sq_sqrt hmp.le]
        field_simp [hmp.ne']
      have hp := hpure φ hφ_norm
      rw [hsh] at hp
      have hmul := mul_le_mul_of_nonneg_left hp hmp.le
      rw [hscale_kin, hscale_mp, hscale_mp]
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hterm_i i) (u.nonneg i)
  simp only [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum
  have hrew : (-measKin u hD hQ z b - measPhi u Q z b / 2) * measProb u Q z =
      -(measProb u Q z * measKin u hD hQ z b) - measProb u Q z * (measPhi u Q z b / 2) := by ring
  have hrew2 : (-measMean u Q z (fun y => c_floor (occupants h (torLift b) y).card) +
        C_single * (1 + Lc) * h ^ (d - 1)) * measProb u Q z =
      -(measProb u Q z * measMean u Q z (fun y => c_floor (occupants h (torLift b) y).card)) +
        C_single * (1 + Lc) * h ^ (d - 1) * measProb u Q z := by ring
  rw [hrew, hrew2, hkin_sum, hphi_sum, hcf_sum, hprob_eq]
  have hmul_c : C_single * (1 + Lc) * h ^ (d - 1) * ∑ i, u.p i * (Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD)).mass =
      ∑ i, u.p i * ((C_single * 1 + C_single * Lc) * h ^ (d - 1) * (Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD)).mass) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have hmul_p : -(1 / 2) * ∑ i, u.p i * Slice.meanPotential (Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD))
        (links g.φ h (torLift b) (torLift b)) =
      -(∑ i, u.p i * ((1 / 2) * Slice.meanPotential (Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD))
        (links g.φ h (torLift b) (torLift b)))) := by
    rw [neg_mul]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hmul_c, hmul_p]; linarith

/-! ## Step 4: Orthant decomposition and 1D-ring pigeonhole boundary count -/

/-- Orthant subset of `B ⊆ Block d ν` for shift `s` and wrap signature `σ : Fin d → Bool`
(`σ a = false` means no wrap in coordinate `a`; `σ a = true` means wrap in coordinate `a`). -/
def orthB [NeZero ν] (B : Finset (Block d ν)) (s : Block d ν) (σ : Fin d → Bool) : Finset (Block d ν) :=
  B.filter fun b => ∀ a : Fin d, ((b a).val + (s a).val < ν) ↔ σ a = false

def S_orth [NeZero ν] (B : Finset (Block d ν)) (s : Block d ν) (σ : Fin d → Bool) : Finset (Site d) :=
  (orthB B s σ).image torLift

def shiftVec (ν : ℕ) (h : ℝ) (s : Block d ν) (σ : Fin d → Bool) : Pt d :=
  fun a => if σ a = false then ((s a).val : ℝ) * h else (((s a).val : ℝ) - (ν : ℝ)) * h

lemma orthB_disjoint [NeZero ν] (B : Finset (Block d ν)) (s : Block d ν) {σ₁ σ₂ : Fin d → Bool}
    (hne : σ₁ ≠ σ₂) : Disjoint (orthB B s σ₁) (orthB B s σ₂) := by
  refine Finset.disjoint_left.mpr fun b h1 h2 => hne (funext fun a => ?_)
  have p1 := (Finset.mem_filter.mp h1).2 a
  have p2 := (Finset.mem_filter.mp h2).2 a
  cases hσ1 : σ₁ a <;> cases hσ2 : σ₂ a <;> simp_all

lemma orthB_biUnion [NeZero ν] (B : Finset (Block d ν)) (s : Block d ν) :
    (Finset.univ : Finset (Fin d → Bool)).biUnion (orthB B s) = B := by
  ext b; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, orthB, Finset.mem_filter]
  constructor
  · rintro ⟨_, hb, _⟩; exact hb
  · intro hb; exact ⟨fun a => decide ¬((b a).val + (s a).val < ν), hb, fun a => by
      by_cases h : (b a).val + (s a).val < ν <;> simp [h]⟩

lemma S_orth_sub_board [NeZero ν] (B : Finset (Block d ν)) (s : Block d ν) (σ : Fin d → Bool) :
    S_orth B s σ ⊆ board d ν := by
  intro t ht
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ht
  exact Finset.mem_image.mpr ⟨fun a => ⟨(b a).val, (b a).val_lt⟩, Finset.mem_univ _, rfl⟩

lemma S_orth_disjoint [NeZero ν] (B : Finset (Block d ν)) (s : Block d ν) {σ₁ σ₂ : Fin d → Bool}
    (hne : σ₁ ≠ σ₂) : Disjoint (S_orth B s σ₁) (S_orth B s σ₂) := by
  refine Finset.disjoint_left.mpr fun t h1 h2 => ?_
  obtain ⟨b₁, hb1, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨b₂, hb2, heq⟩ := Finset.mem_image.mp h2
  have hb : b₁ = b₂ := funext fun a => by
    have ha := congrFun heq a; simp only [torLift, Nat.cast_inj] at ha
    exact (ZMod.val_injective ν) ha.symm
  exact Finset.disjoint_left.mp (orthB_disjoint B s hne) hb1 (hb ▸ hb2)

lemma shift_box_mem [NeZero ν] {h : ℝ} {B : Finset (Block d ν)} {s : Block d ν} {σ : Fin d → Bool}
    {b : Block d ν} (hb : b ∈ orthB B s σ) {y : Pt d} (hy : y ∈ box h (torLift b)) :
    y + shiftVec ν h s σ ∈ box h (torLift (b + s)) := by
  intro a _
  have hba := hy a (mem_univ a)
  have hcond := (Finset.mem_filter.mp hb).2 a
  simp only [torLift, mem_Ico, Int.cast_natCast, Pi.add_apply, shiftVec] at hba ⊢
  have hv1 := (b a).val_lt; have hv2 := (s a).val_lt
  cases hσ : σ a
  · have hlt : (b a).val + (s a).val < ν := hcond.mpr hσ
    have hval : (b a + s a).val = (b a).val + (s a).val := by
      rw [ZMod.val_add, Nat.mod_eq_of_lt hlt]
    simp only [ite_true, hval, Nat.cast_add, mul_add]
    constructor <;> linarith [hba.1, hba.2]
  · have hge : ν ≤ (b a).val + (s a).val := by
      by_contra! hlt; exact Bool.noConfusion (hσ.symm.trans (hcond.mp hlt))
    have hval : (b a + s a).val = (b a).val + (s a).val - ν := by
      rw [ZMod.val_add]
      have hlt2 : (b a).val + (s a).val - ν < ν := by omega
      have hrew : (b a).val + (s a).val = ((b a).val + (s a).val - ν) + ν := by omega
      conv_lhs => rw [hrew]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    simp only [Bool.true_eq_false, ite_false, hval, Nat.cast_sub hge, Nat.cast_add, mul_sub, mul_add, sub_mul]
    constructor <;> linarith [hba.1, hba.2]

/-- 1D-ring pigeonhole + orthant boundary count:
for any `m` subsets `B j ⊆ Block d ν` whose shifted images `(B j).image (· + sh j)` are pairwise disjoint,
`∑ j, ∑ σ, |boundaryCells (S_orth (B j) (sh j) σ)| ≤ 4 * d * ν^(d-1) + (1 + 2 * d) * ∑ j, |torBoundary (B j)|`. -/
lemma orthant_boundary_le [NeZero ν] (hd : 1 ≤ d) {m : ℕ}
    (sh : Fin m → Block d ν) (B : Fin m → Finset (Block d ν))
    (hdisj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint ((B j₁).image (· + sh j₁)) ((B j₂).image (· + sh j₂))) :
    ∑ j : Fin m, ∑ σ : Fin d → Bool, ((boundaryCells (S_orth (B j) (sh j) σ)).card : ℝ) ≤
      4 * (d : ℝ) * (ν : ℝ) ^ (d - 1) + (1 + 2 * (d : ℝ)) * ∑ j : Fin m, ((torBoundary (B j)).card : ℝ) := by
  classical
  have hν_pos : 0 < ν := NeZero.pos ν
  -- Helper: cardinality of slice {b : Block d ν | b a = v} is ν^(d - 1)!
  have hslice_card (a : Fin d) (v : ZMod ν) :
      (Finset.univ.filter fun b : Block d ν => b a = v).card = ν ^ (d - 1) := by
    let e : {b : Block d ν // b a = v} ≃ ({i : Fin d // i ≠ a} → ZMod ν) :=
      { toFun := fun ⟨b, _⟩ i => b i.1
        invFun := fun f => ⟨fun i => if h : i = a then v else f ⟨i, h⟩, by simp⟩
        left_inv := fun ⟨b, hb⟩ => Subtype.ext (funext fun i => by by_cases h : i = a; subst h; simp [hb]; simp [h])
        right_inv := fun f => funext fun ⟨i, hi⟩ => by simp [hi] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, ZMod.card,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  -- 1. Shifted face count: ∑ j, |{b ∈ B j | ((b + sh j) a).val = v}| ≤ ν^(d - 1) by disjointness!
  have hshifted_face (a : Fin d) (v : ZMod ν) :
      ∑ j : Fin m, ((B j).filter fun b => (b + sh j) a = v).card ≤ ν ^ (d - 1) := by
    have hcard_j (j : Fin m) :
        ((B j).filter fun b => (b + sh j) a = v).card =
        (((B j).image (· + sh j)).filter fun c => c a = v).card := by
      refine Finset.card_bij (fun b _ => b + sh j)
        (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b, (Finset.mem_filter.mp hb).1, rfl⟩,
          (Finset.mem_filter.mp hb).2⟩)
        (fun b₁ _ b₂ _ heq => add_right_cancel heq)
        (fun c hc => by
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc).1
          exact ⟨b, Finset.mem_filter.mpr ⟨hb, (Finset.mem_filter.mp hc).2⟩, rfl⟩)
    simp_rw [hcard_j]
    have hdisj_f : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
        (fun j => ((B j).image (· + sh j)).filter fun c => c a = v) := fun j₁ _ j₂ _ hne =>
      (hdisj j₁ j₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.card_biUnion hdisj_f]
    refine (Finset.card_le_card fun c hc => ?_).trans_eq (hslice_card a v)
    obtain ⟨_, _, hc'⟩ := Finset.mem_biUnion.mp hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, (Finset.mem_filter.mp hc').2⟩
  -- 2. Unshifted face count (1D-ring pigeonhole!):
  -- ∑ j, |{b ∈ B j | b a = v}| ≤ ν^(d - 1) + ∑ j, |torBoundary (B j)|!
  have hunshifted_face (a : Fin d) (v : ZMod ν) :
      ∑ j : Fin m, ((B j).filter fun b => b a = v).card ≤
        ν ^ (d - 1) + ∑ j : Fin m, (torBoundary (B j)).card := by
    let Full (j : Fin m) := (B j).filter fun b => b a = v ∧ ∀ t : ZMod ν, Function.update b a t ∈ B j
    let Part (j : Fin m) := (B j).filter fun b => b a = v ∧ ∃ t : ZMod ν, Function.update b a t ∉ B j
    have hsplit (j : Fin m) : ((B j).filter fun b => b a = v).card ≤ (Full j).card + (Part j).card := by
      refine (Finset.card_le_card fun b hb => ?_).trans (Finset.card_union_le _ _)
      obtain ⟨hbB, hba⟩ := Finset.mem_filter.mp hb
      by_cases hall : ∀ t : ZMod ν, Function.update b a t ∈ B j
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbB, hba, hall⟩)
      · push Not at hall; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbB, hba, hall⟩)
    -- Full lines shift to full lines in (B j).image (· + sh j), hence pairwise disjoint at shifted coord v!
    have hfull_le : ∑ j : Fin m, (Full j).card ≤ ν ^ (d - 1) := by
      have hsub_j (j : Fin m) : (Full j).card ≤ ((B j).filter fun b => (b + sh j) a = v).card := by
        refine Finset.card_le_card_of_injOn (fun b => Function.update b a (v - sh j a)) ?_ ?_
        · intro b hb
          obtain ⟨_, _, hall⟩ := Finset.mem_filter.mp hb
          exact Finset.mem_filter.mpr ⟨hall (v - sh j a), by simp⟩
        · intro b₁ hb₁ b₂ hb₂ heq
          have ha1 := (Finset.mem_filter.mp hb₁).2.1
          have ha2 := (Finset.mem_filter.mp hb₂).2.1
          funext i
          by_cases hia : i = a
          · subst hia; exact ha1.trans ha2.symm
          · have hi := congrFun heq i; simpa [Function.update, hia] using hi
      exact (Finset.sum_le_sum fun j _ => hsub_j j).trans (hshifted_face a v)
    -- Partial lines each contain at least one torBoundary element on the same fiber!
    have hpart_le (j : Fin m) : (Part j).card ≤ (torBoundary (B j)).card := by
      have hex (b : Block d ν) (hb : b ∈ Part j) :
          ∃ t : ZMod ν, Function.update b a t ∈ torBoundary (B j) := by
        obtain ⟨hbB, hba, t₁, ht1⟩ := Finset.mem_filter.mp hb
        -- Walk from k = 0 (at b a = v, in B j) up to (t₁ - v).val (at t₁, not in B j)!
        let P_nat : ℕ → Prop := fun k => Function.update b a (v + (k : ZMod ν)) ∉ B j
        have hex_k : ∃ k : ℕ, P_nat k := ⟨(t₁ - v).val, by
          unfold P_nat; simp only [ZMod.natCast_zmod_val, add_sub_cancel]; exact ht1⟩
        let k₀ := Nat.find hex_k
        have hk₀_out : P_nat k₀ := Nat.find_spec hex_k
        have hk₀_pos : 0 < k₀ := by
          by_contra! h0; have hk0 : k₀ = 0 := by omega
          apply hk₀_out; change Function.update b a (v + (k₀ : ZMod ν)) ∉ B j at hk₀_out
          rw [hk0, Nat.cast_zero, add_zero, ← hba, Function.update_eq_self]; exact hbB
        have hk₀_in : Function.update b a (v + ((k₀ - 1 : ℕ) : ZMod ν)) ∈ B j := by
          by_contra hnot; exact Nat.find_min hex_k (by omega : k₀ - 1 < k₀) hnot
        refine ⟨v + ((k₀ - 1 : ℕ) : ZMod ν), Finset.mem_filter.mpr ⟨hk₀_in,
          Function.update b a (v + (k₀ : ZMod ν)), ?_, hk₀_out⟩⟩
        -- TorNb between update b a (v + k₀ - 1) and update b a (v + k₀)!
        refine ⟨fun heq => hk₀_out (heq ▸ hk₀_in), ?_⟩
        rw [torDist_le_iff]; intro i
        by_cases hia : i = a
        · subst hia
          have hdiff : Function.update b i (v + ((k₀ - 1 : ℕ) : ZMod ν)) i -
              Function.update b i (v + (k₀ : ZMod ν)) i = -(1 : ZMod ν) := by
            simp only [Function.update_self]
            have hk_eq : k₀ = k₀ - 1 + 1 := by omega
            have hcast : (k₀ : ZMod ν) = ((k₀ - 1 : ℕ) : ZMod ν) + 1 := by
              calc (k₀ : ZMod ν) = (((k₀ - 1 + 1 : ℕ)) : ZMod ν) := congrArg Nat.cast hk_eq
                _ = ((k₀ - 1 : ℕ) : ZMod ν) + 1 := by push_cast; rfl
            rw [hcast]; ring
          rw [hdiff, torCoord_neg]
          unfold torCoord
          rcases eq_or_ne ν 1 with rfl | hne1
          · simp
          · have : Fact (1 < ν) := ⟨by omega⟩
            rw [ZMod.val_one]; exact min_le_left _ _
        · simp [Function.update, hia, torCoord]
      choose f_t hf_t using fun b (hb : b ∈ Part j) => hex b hb
      refine Finset.card_le_card_of_injOn (fun b => if h : b ∈ Part j then Function.update b a (f_t b h) else b)
        (fun b hb => by rw [Finset.mem_coe]; dsimp only; rw [dite_eq_left (Finset.mem_coe.mp hb)]; exact hf_t b (Finset.mem_coe.mp hb))
        (fun b₁ hb₁ b₂ hb₂ heq => ?_)
      dsimp only at heq
      rw [dite_eq_left (Finset.mem_coe.mp hb₁), dite_eq_left (Finset.mem_coe.mp hb₂)] at heq
      have ha1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb₁)).2.1
      have ha2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb₂)).2.1
      funext i
      by_cases hia : i = a
      · subst hia; exact ha1.trans ha2.symm
      · have hi := congrFun heq i; simpa [Function.update, hia] using hi
    calc ∑ j : Fin m, ((B j).filter fun b => b a = v).card
        ≤ ∑ j : Fin m, ((Full j).card + (Part j).card) := Finset.sum_le_sum fun j _ => hsplit j
      _ = (∑ j : Fin m, (Full j).card) + (∑ j : Fin m, (Part j).card) := Finset.sum_add_distrib
      _ ≤ ν ^ (d - 1) + ∑ j : Fin m, (torBoundary (B j)).card :=
          add_le_add hfull_le (Finset.sum_le_sum fun j _ => hpart_le j)
  -- 3. Every cell torLift b ∈ boundaryCells (S_orth (B j) (sh j) σ) lies in torBoundary (B j),
  --    or on a face b a ∈ {0, -1}, or on a shifted face (b + sh j) a ∈ {0, -1}!
  have hcell_j (j : Fin m) :
      ∑ σ : Fin d → Bool, (boundaryCells (S_orth (B j) (sh j) σ)).card ≤
        (torBoundary (B j)).card +
        ∑ a : Fin d, (((B j).filter fun b => b a = 0).card + ((B j).filter fun b => b a = -1).card +
          ((B j).filter fun b => (b + sh j) a = 0).card + ((B j).filter fun b => (b + sh j) a = -1).card) := by
    let Bad (j : Fin m) : Finset (Block d ν) :=
      torBoundary (B j) ∪ Finset.univ.biUnion fun a : Fin d =>
        ((B j).filter fun b => b a = 0) ∪ ((B j).filter fun b => b a = -1) ∪
        ((B j).filter fun b => (b + sh j) a = 0) ∪ ((B j).filter fun b => (b + sh j) a = -1)
    have hdisj_σ : ((Finset.univ : Finset (Fin d → Bool)) : Set (Fin d → Bool)).PairwiseDisjoint
        (fun σ => boundaryCells (S_orth (B j) (sh j) σ)) := fun σ₁ _ σ₂ _ hne =>
      (S_orth_disjoint (B j) (sh j) hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.card_biUnion hdisj_σ]
    have hsub_img : (Finset.univ.biUnion fun σ => boundaryCells (S_orth (B j) (sh j) σ)) ⊆
        (Bad j).image torLift := by
      intro t ht
      obtain ⟨σ, _, ht_bd⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨ht_S, c_site, hc_not, hc_adj⟩ := Finset.mem_filter.mp ht_bd
      obtain ⟨b, hb_orth, rfl⟩ := Finset.mem_image.mp ht_S
      have hbB : b ∈ B j := (Finset.mem_filter.mp hb_orth).1
      refine Finset.mem_image.mpr ⟨b, ?_, rfl⟩
      by_cases h0 : ∃ a : Fin d, b a = 0 ∨ b a = -1 ∨ (b + sh j) a = 0 ∨ (b + sh j) a = -1
      · obtain ⟨a, ha⟩ := h0
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ?_⟩)
        rcases ha with h | h | h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbB, h⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbB, h⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbB, h⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbB, h⟩)
      · push Not at h0
        have hv_pos (i : Fin d) : 0 < (b i).val :=
          Nat.pos_of_ne_zero fun hz => (h0 i).1 ((ZMod.val_eq_zero (b i)).mp hz)
        have hv_lt (i : Fin d) : (b i).val + 1 < ν := by
          by_contra! hge
          have heq : (b i).val = ν - 1 := by have := (b i).val_lt; omega
          apply (h0 i).2.1
          have h1 : (b i) + 1 = 0 := by
            rcases eq_or_ne ν 1 with rfl | hne1; · exact Subsingleton.elim _ _
            rw [← ZMod.val_eq_zero, ZMod.val_add]
            have : Fact (1 < ν) := ⟨by omega⟩
            rw [ZMod.val_one, heq, Nat.sub_add_cancel (by omega : 1 ≤ ν), Nat.mod_self]
          exact eq_neg_of_add_eq_zero_left h1
        have hc_range (i : Fin d) : 0 ≤ c_site i ∧ c_site i < (ν : ℤ) := by
          have habs := abs_le.mp (hc_adj i)
          simp only [torLift] at habs
          have := hv_pos i; have := hv_lt i; omega
        let b' : Block d ν := fun i => ((c_site i).toNat : ZMod ν)
        have hb'_val (i : Fin d) : (b' i).val = (c_site i).toNat :=
          ZMod.val_natCast_of_lt (by have := hc_range i; omega)
        have hlift_b' : torLift b' = c_site := funext fun i => by
          simp only [torLift, hb'_val i]; have := hc_range i; omega
        have hb'_orth : b' ∈ B j → b' ∈ orthB (B j) (sh j) σ := by
          intro hb'B
          refine Finset.mem_filter.mpr ⟨hb'B, fun i => ?_⟩
          have hcond := (Finset.mem_filter.mp hb_orth).2 i
          have hs_ne0 : ((b i + sh j i).val) ≠ 0 := fun hz => (h0 i).2.2.1 ((ZMod.val_eq_zero _).mp hz)
          have hs_ne1 : ((b i + sh j i).val) ≠ ν - 1 := fun hz => (h0 i).2.2.2 (by
            have h1 : (b i + sh j i) + 1 = 0 := by
              rw [← ZMod.val_eq_zero, ZMod.val_add]
              rcases eq_or_ne ν 1 with rfl | hne1; · omega
              have : Fact (1 < ν) := ⟨by omega⟩
              rw [ZMod.val_one, hz, Nat.sub_add_cancel (by omega : 1 ≤ ν), Nat.mod_self]
            exact eq_neg_of_add_eq_zero_left h1)
          have habs := abs_le.mp (hc_adj i); simp only [torLift] at habs
          have hstep : ((b' i).val : ℤ) - ((b i).val : ℤ) = c_site i - ((b i).val : ℤ) := by
            rw [hb'_val i]; have := hc_range i; omega
          have hmod := ZMod.val_add (b i) (sh j i)
          have hv1 := (b i).val_lt; have hv2 := (sh j i).val_lt
          have hiff : ((b' i).val + (sh j i).val < ν) ↔ ((b i).val + (sh j i).val < ν) := by
            by_cases hlt : (b i).val + (sh j i).val < ν
            · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
            · have hmod2 : ((b i).val + (sh j i).val) % ν = (b i).val + (sh j i).val - ν := by
                have hlt2 : (b i).val + (sh j i).val - ν < ν := by omega
                have hrew : (b i).val + (sh j i).val = ((b i).val + (sh j i).val - ν) + ν := by omega
                conv_lhs => rw [hrew]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
              rw [hmod2] at hmod; omega
          exact hiff.trans hcond
        have hb'_notB : b' ∉ B j := fun hb'B =>
          hc_not (hlift_b' ▸ Finset.mem_image.mpr ⟨b', hb'_orth hb'B, rfl⟩)
        refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbB, b', ?_, hb'_notB⟩)
        refine ⟨fun heq => hb'_notB (heq ▸ hbB), ?_⟩
        rw [torDist_le_iff]; intro i
        have habs := abs_le.mp (hc_adj i); simp only [torLift] at habs
        have hstep : ((b' i).val : ℤ) - ((b i).val : ℤ) = c_site i - ((b i).val : ℤ) := by
          rw [hb'_val i]; have := hc_range i; omega
        have hcases : (b' i).val = (b i).val ∨ (b' i).val = (b i).val + 1 ∨ (b i).val = (b' i).val + 1 := by omega
        rcases hcases with he | he | he
        · have : b i - b' i = 0 := sub_eq_zero.mpr (ZMod.val_injective ν he.symm)
          rw [this, torCoord]; simp
        · have : b i - b' i = -(1 : ZMod ν) := by
            have h1 : b' i = b i + 1 := by
              rw [← ZMod.natCast_zmod_val (b' i), he, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
            rw [h1]; ring
          rw [this, torCoord_neg]; unfold torCoord
          rcases eq_or_ne ν 1 with rfl | hne1; · simp
          have : Fact (1 < ν) := ⟨by omega⟩; rw [ZMod.val_one]; exact min_le_left _ _
        · have : b i - b' i = (1 : ZMod ν) := by
            have h1 : b i = b' i + 1 := by
              rw [← ZMod.natCast_zmod_val (b i), he, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
            rw [h1]; ring
          rw [this]; unfold torCoord
          rcases eq_or_ne ν 1 with rfl | hne1; · simp
          have : Fact (1 < ν) := ⟨by omega⟩; rw [ZMod.val_one]; exact min_le_left _ _
    calc _ ≤ ((Bad j).image torLift).card := Finset.card_le_card hsub_img
      _ ≤ (Bad j).card := Finset.card_image_le
      _ ≤ (torBoundary (B j)).card + _ := by
          unfold Bad
          refine (Finset.card_union_le _ _).trans (add_le_add le_rfl (Finset.card_biUnion_le.trans ?_))
          refine Finset.sum_le_sum fun a _ => ?_
          exact (Finset.card_union_le _ _).trans (add_le_add ((Finset.card_union_le _ _).trans
            (add_le_add (Finset.card_union_le _ _) le_rfl)) le_rfl)
  -- Sum hcell_j over j : Fin m and apply hshifted_face and hunshifted_face!
  have htot_nat : ∑ j : Fin m, ∑ σ : Fin d → Bool, (boundaryCells (S_orth (B j) (sh j) σ)).card ≤
      4 * d * ν ^ (d - 1) + (1 + 2 * d) * ∑ j : Fin m, (torBoundary (B j)).card := by
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hcell_j j
    rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin d)))] at h1
    have ha (a : Fin d) :
        ∑ j : Fin m, (((B j).filter fun b => b a = 0).card + ((B j).filter fun b => b a = -1).card +
          ((B j).filter fun b => (b + sh j) a = 0).card + ((B j).filter fun b => (b + sh j) a = -1).card) ≤
        4 * ν ^ (d - 1) + 2 * ∑ j : Fin m, (torBoundary (B j)).card := by
      simp only [Finset.sum_add_distrib]
      have u1 := hunshifted_face a 0
      have u2 := hunshifted_face a (-1)
      have s1 := hshifted_face a 0
      have s2 := hshifted_face a (-1)
      omega
    have h2 : ∑ a : Fin d, ∑ j : Fin m,
        (((B j).filter fun b => b a = 0).card + ((B j).filter fun b => b a = -1).card +
          ((B j).filter fun b => (b + sh j) a = 0).card + ((B j).filter fun b => (b + sh j) a = -1).card) ≤
        4 * d * ν ^ (d - 1) + 2 * d * ∑ j : Fin m, (torBoundary (B j)).card := by
      calc ∑ a : Fin d, _ ≤ ∑ _a : Fin d, (4 * ν ^ (d - 1) + 2 * ∑ j : Fin m, (torBoundary (B j)).card) :=
            Finset.sum_le_sum fun a _ => ha a
        _ = d * (4 * ν ^ (d - 1) + 2 * ∑ j : Fin m, (torBoundary (B j)).card) := by simp
        _ = 4 * d * ν ^ (d - 1) + 2 * d * ∑ j : Fin m, (torBoundary (B j)).card := by ring
    calc _ ≤ (∑ j : Fin m, (torBoundary (B j)).card) +
          (4 * d * ν ^ (d - 1) + 2 * d * ∑ j : Fin m, (torBoundary (B j)).card) := h1.trans (add_le_add le_rfl h2)
      _ = 4 * d * ν ^ (d - 1) + (1 + 2 * d) * ∑ j : Fin m, (torBoundary (B j)).card := by ring
  exact_mod_cast htot_nat

/-! ## Step 5: Disjoint-union smooth mask `unionMask` -/

private lemma contDiff_finset_prod_aux {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset α) (f : α → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have heq : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma eventually_all_finset_aux {α β : Type*} {l : Filter β} {s : Finset α}
    {p : α → β → Prop} (h : ∀ i ∈ s, ∀ᶠ y in l, p i y) :
    ∀ᶠ y in l, ∀ i ∈ s, p i y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .of_forall fun _ _ h => absurd h (Finset.notMem_empty _)
  | insert a s ha ih =>
    filter_upwards [h a (Finset.mem_insert_self a s), ih fun i hi => h i (Finset.mem_insert_of_mem hi)] with y hya hys i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hya
    · exact hys i his

private lemma fderiv_finset_prod_aux {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq α] (s : Finset α) (f : α → E → ℝ) (x : E)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    fderiv ℝ (fun y => ∏ i ∈ s, f i y) x =
      ∑ i ∈ s, (∏ j ∈ s.erase i, f j x) • fderiv ℝ (f i) x := by
  induction s using Finset.induction_on with
  | empty => simp [fderiv_const_apply]
  | insert a s ha ih =>
    have heq : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y := by
      funext y; exact Finset.prod_insert ha
    have hds : DifferentiableAt ℝ (fun y => ∏ i ∈ s, f i y) x := by
      have hsub : ∀ t : Finset α, t ⊆ s → DifferentiableAt ℝ (fun y => ∏ i ∈ t, f i y) x := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; simpa using differentiableAt_const (1 : ℝ)
        | insert b t hb iht =>
          intro ht
          have h1 : (fun y => ∏ i ∈ insert b t, f i y) = fun y => f b y * ∏ i ∈ t, f i y := by
            funext y; exact Finset.prod_insert hb
          rw [h1]
          exact (hf b (Finset.mem_insert_of_mem (ht (Finset.mem_insert_self b t)))).mul
            (iht fun i hi => ht (Finset.mem_insert_of_mem hi))
      exact hsub s Finset.Subset.rfl
    rw [heq]
    change fderiv ℝ (f a * fun y => ∏ i ∈ s, f i y) x = _
    rw [fderiv_mul (hf a (Finset.mem_insert_self a s)) hds,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha,
      Finset.erase_insert ha, add_comm, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ a := fun h => ha (h ▸ hi)
    rw [smul_smul, Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]

/-- Smooth mask whose `true` component is the sum of `mask hB (D σ) g.r` over pairwise disjoint
regions `D σ` (separated by `≥ 2 * g.r` on their `deep` supports!). -/
def unionMask {ι : Type*} [Fintype ι] {B_p R : ℝ} (hB : ProfileBound B_p)
    (D : ι → Set (Pt d)) (hR : 0 ≤ R) (hdisj : ∀ i j, i ≠ j → Disjoint (D i) (D j)) : Mask d where
  u z x := match z with
    | true => ∑ i : ι, (Corridor.mask hB (D i) R).u true x
    | false => ∏ i : ι, (Corridor.mask hB (D i) R).u false x
  smooth z := by
    cases z
    · exact contDiff_finset_prod_aux Finset.univ (fun i x => (Corridor.mask hB (D i) R).u false x)
        fun i _ => (Corridor.mask hB (D i) R).smooth false
    · exact ContDiff.sum fun i _ => (Corridor.mask hB (D i) R).smooth true
  squares x := by
    classical
    simp only [Fintype.sum_bool]
    by_cases hx : ∃ i : ι, x ∈ D i
    · obtain ⟨i₀, hi₀⟩ := hx
      have hother (j : ι) (hne : j ≠ i₀) :
          (Corridor.mask hB (D j) R).u true x = 0 ∧ (Corridor.mask hB (D j) R).u false x = 1 := by
        have hnot : x ∉ D j := fun hj => Set.disjoint_left.mp (hdisj j i₀ hne) hj hi₀
        have hd := depth_neg hR hnot
        exact ⟨rise_zero _ hd.le, fall_one _ hd.le⟩
      have hs : ∑ i : ι, (Corridor.mask hB (D i) R).u true x = (Corridor.mask hB (D i₀) R).u true x :=
        Finset.sum_eq_single i₀ (fun j _ hne => (hother j hne).1) (by simp)
      have hp : ∏ i : ι, (Corridor.mask hB (D i) R).u false x = (Corridor.mask hB (D i₀) R).u false x :=
        Finset.prod_eq_single i₀ (fun j _ hne => (hother j hne).2) (by simp)
      rw [hs, hp]
      have hsq := (Corridor.mask hB (D i₀) R).squares x
      simpa only [Fintype.sum_bool] using hsq
    · push Not at hx
      have hall (i : ι) : (Corridor.mask hB (D i) R).u true x = 0 ∧ (Corridor.mask hB (D i) R).u false x = 1 := by
        have hd := depth_neg hR (hx i); exact ⟨rise_zero _ hd.le, fall_one _ hd.le⟩
      simp [hall]
  bound := B_p
  nn := hB.1
  grad z x := by
    classical
    by_cases hx : ∃ i : ι, x ∈ D i
    · obtain ⟨i₀, hi₀⟩ := hx
      have hloc (j : ι) (hne : j ≠ i₀) : ∀ w, (Corridor.mask hB (D j) R).u w =ᶠ[𝓝 x]
          fun _ => if w then 0 else 1 := fun w => by
        have hnot : x ∉ D j := fun hj => Set.disjoint_left.mp (hdisj j i₀ hne) hj hi₀
        have hd : depth (D j) R x < 0 := depth_neg hR hnot
        filter_upwards [(depth_smooth (D j) R).continuous.continuousAt.eventually (Iio_mem_nhds hd)] with y hy
        cases w
        · simp [Corridor.mask, Corridor.profile, fall_one _ hy.le]
        · simp [Corridor.mask, Corridor.profile, rise_zero _ hy.le]
      cases z
      · have heq : (fun y => ∏ i : ι, (Corridor.mask hB (D i) R).u false y) =ᶠ[𝓝 x] (Corridor.mask hB (D i₀) R).u false := by
          have hall : ∀ᶠ y in 𝓝 x, ∀ j ∈ (Finset.univ : Finset ι).erase i₀, (Corridor.mask hB (D j) R).u false y = 1 :=
            eventually_all_finset_aux fun j hj => (hloc j (Finset.ne_of_mem_erase hj) false).mono fun _ h => by simpa using h
          filter_upwards [hall] with y hy
          exact Finset.prod_eq_single i₀ (fun j _ hne => hy j (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)) (by simp)
        rw [heq.fderiv_eq]; exact (Corridor.mask hB (D i₀) R).grad false x
      · have heq : (fun y => ∑ i : ι, (Corridor.mask hB (D i) R).u true y) =ᶠ[𝓝 x] (Corridor.mask hB (D i₀) R).u true := by
          have hall : ∀ᶠ y in 𝓝 x, ∀ j ∈ (Finset.univ : Finset ι).erase i₀, (Corridor.mask hB (D j) R).u true y = 0 :=
            eventually_all_finset_aux fun j hj => (hloc j (Finset.ne_of_mem_erase hj) true).mono fun _ h => by simpa using h
          filter_upwards [hall] with y hy
          exact Finset.sum_eq_single i₀ (fun j _ hne => hy j (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)) (by simp)
        rw [heq.fderiv_eq]; exact (Corridor.mask hB (D i₀) R).grad true x
    · push Not at hx
      have hloc (j : ι) : ∀ w, (Corridor.mask hB (D j) R).u w =ᶠ[𝓝 x] fun _ => if w then 0 else 1 := fun w => by
        have hd : depth (D j) R x < 0 := depth_neg hR (hx j)
        filter_upwards [(depth_smooth (D j) R).continuous.continuousAt.eventually (Iio_mem_nhds hd)] with y hy
        cases w
        · simp [Corridor.mask, Corridor.profile, fall_one _ hy.le]
        · simp [Corridor.mask, Corridor.profile, rise_zero _ hy.le]
      cases z
      · have heq : (fun y => ∏ i : ι, (Corridor.mask hB (D i) R).u false y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
          have hall : ∀ᶠ y in 𝓝 x, ∀ j ∈ (Finset.univ : Finset ι), (Corridor.mask hB (D j) R).u false y = 1 :=
            eventually_all_finset_aux fun j _ => (hloc j false).mono fun _ h => by simpa using h
          filter_upwards [hall] with y hy; exact Finset.prod_eq_one fun j hj => hy j hj
        rw [heq.fderiv_eq, fderiv_const_apply, norm_zero]; exact hB.1
      · have heq : (fun y => ∑ i : ι, (Corridor.mask hB (D i) R).u true y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          have hall : ∀ᶠ y in 𝓝 x, ∀ j ∈ (Finset.univ : Finset ι), (Corridor.mask hB (D j) R).u true y = 0 :=
            eventually_all_finset_aux fun j _ => (hloc j true).mono fun _ h => by simpa using h
          filter_upwards [hall] with y hy; exact Finset.sum_eq_zero fun j hj => hy j hj
        rw [heq.fderiv_eq, fderiv_const_apply, norm_zero]; exact hB.1

lemma unionMask_fits {ι : Type*} [Fintype ι] {B_p R : ℝ} (hB : ProfileBound B_p)
    (D : ι → Set (Pt d)) (m : ι → ℝ) (hR : 0 ≤ R)
    (hmeas : ∀ i, MeasurableSet (D i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hstrip : ∀ i, StripBound (D i) R (m i)) :
    (unionMask hB D hR hdisj).Fits (⋃ i, D i) (⋃ i, deep (D i) R)
      (∑ i, m i) ((∑ i, m i) * slopeCost d B_p) := by
  classical
  let w := unionMask hB D hR hdisj
  refine ⟨MeasurableSet.iUnion hmeas, iUnion_mono fun i => deep_sub (D i) hR, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, hi⟩ : ∃ i, (Corridor.mask hB (D i) R).u true y ≠ 0 := by
      by_contra! h0; exact hy (Finset.sum_eq_zero fun i _ => h0 i)
    exact mem_iUnion.mpr ⟨i, mask_support hB (D i) R y hi⟩
  · intro y hy
    have hall : ∀ i, y ∉ D i := fun i hi => hy (mem_iUnion.mpr ⟨i, hi⟩)
    have heq : w.u true =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      have h1 : ∀ᶠ z in 𝓝 y, ∀ i ∈ (Finset.univ : Finset ι), (Corridor.mask hB (D i) R).u true z = 0 :=
        eventually_all_finset_aux fun i _ => by
          have hd := depth_neg hR (hall i)
          filter_upwards [(depth_smooth (D i) R).continuous.continuousAt.eventually (Iio_mem_nhds hd)] with z hz
          exact rise_zero _ hz.le
      filter_upwards [h1] with z hz; exact Finset.sum_eq_zero fun i hi => hz i hi
    rw [heq.fderiv_eq, fderiv_const_apply]
  · intro N x hx
    have hsub : w.lost (⋃ i, D i) x ⊆ Finset.univ.biUnion fun i => selected (stripSet (D i) R) x := by
      intro k hk
      obtain ⟨hk_in, hk_f⟩ := Finset.mem_filter.mp hk
      obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (mem_selected.mp hk_in)
      refine Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, mem_selected.mpr ⟨hi₀, fun hdeep => hk_f ?_⟩⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (fall_zero _ (depth_big hdeep).le)
    calc ((w.lost (⋃ i, D i) x).card : ℝ)
        ≤ ((Finset.univ.biUnion fun i => selected (stripSet (D i) R) x).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ i : ι, ((selected (stripSet (D i) R) x).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ i : ι, m i := Finset.sum_le_sum fun i _ => hstrip i N x hx
  · intro N x hx
    have hgrad_le (k : Fin N) :
        ∑ a : Fin d, ∑ z : Bool, fderiv ℝ (w.u z) (x k) (Pi.single a 1) ^ 2 ≤
          ∑ i : ι, ∑ a : Fin d, ∑ z : Bool, fderiv ℝ ((Corridor.mask hB (D i) R).u z) (x k) (Pi.single a 1) ^ 2 := by
      by_cases hxk : ∃ i₀, x k ∈ D i₀
      · obtain ⟨i₀, hi₀⟩ := hxk
        have hloc (j : ι) (hne : j ≠ i₀) (z : Bool) : (Corridor.mask hB (D j) R).u z =ᶠ[𝓝 (x k)] fun _ => if z then 0 else 1 := by
          have hnot : x k ∉ D j := fun hj => Set.disjoint_left.mp (hdisj j i₀ hne) hj hi₀
          have hd := depth_neg hR hnot
          filter_upwards [(depth_smooth (D j) R).continuous.continuousAt.eventually (Iio_mem_nhds hd)] with y hy
          cases z
          · simp [Corridor.mask, Corridor.profile, fall_one _ hy.le]
          · simp [Corridor.mask, Corridor.profile, rise_zero _ hy.le]
        have heq_f (z : Bool) : fderiv ℝ (w.u z) (x k) = fderiv ℝ ((Corridor.mask hB (D i₀) R).u z) (x k) := by
          cases z
          · have h1 : w.u false =ᶠ[𝓝 (x k)] (Corridor.mask hB (D i₀) R).u false := by
              have ha := eventually_all_finset_aux fun j (hj : j ∈ Finset.univ.erase i₀) =>
                (hloc j (Finset.ne_of_mem_erase hj) false).mono fun _ h => by simpa using h
              filter_upwards [ha] with y hy
              exact Finset.prod_eq_single i₀ (fun j _ hne => hy j (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)) (by simp)
            exact h1.fderiv_eq
          · have h1 : w.u true =ᶠ[𝓝 (x k)] (Corridor.mask hB (D i₀) R).u true := by
              have ha := eventually_all_finset_aux fun j (hj : j ∈ Finset.univ.erase i₀) =>
                (hloc j (Finset.ne_of_mem_erase hj) true).mono fun _ h => by simpa using h
              filter_upwards [ha] with y hy
              exact Finset.sum_eq_single i₀ (fun j _ hne => hy j (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)) (by simp)
            exact h1.fderiv_eq
        simp_rw [heq_f]
        exact Finset.single_le_sum (f := fun i => ∑ a : Fin d, ∑ z : Bool,
          fderiv ℝ ((Corridor.mask hB (D i) R).u z) (x k) (Pi.single a 1) ^ 2)
          (fun i _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)
      · push Not at hxk
        have hzero (z : Bool) : fderiv ℝ (w.u z) (x k) = 0 := by
          have hloc (j : ι) : (Corridor.mask hB (D j) R).u z =ᶠ[𝓝 (x k)] fun _ => if z then 0 else 1 := by
            have hd := depth_neg hR (hxk j)
            filter_upwards [(depth_smooth (D j) R).continuous.continuousAt.eventually (Iio_mem_nhds hd)] with y hy
            cases z
            · simp [Corridor.mask, Corridor.profile, fall_one _ hy.le]
            · simp [Corridor.mask, Corridor.profile, rise_zero _ hy.le]
          cases z
          · have h1 : w.u false =ᶠ[𝓝 (x k)] fun _ => (1 : ℝ) := by
              have ha := eventually_all_finset_aux fun j (_ : j ∈ Finset.univ) => (hloc j).mono fun _ h => by simpa using h
              filter_upwards [ha] with y hy; exact Finset.prod_eq_one fun j hj => hy j hj
            rw [h1.fderiv_eq, fderiv_const_apply]
          · have h1 : w.u true =ᶠ[𝓝 (x k)] fun _ => (0 : ℝ) := by
              have ha := eventually_all_finset_aux fun j (_ : j ∈ Finset.univ) => (hloc j).mono fun _ h => by simpa using h
              filter_upwards [ha] with y hy; exact Finset.sum_eq_zero fun j hj => hy j hj
            rw [h1.fderiv_eq, fderiv_const_apply]
        simp only [hzero]; change ∑ _ : Fin d, ∑ _ : Bool, ((0 : ℝ) ^ 2) ≤ _
        simp only [zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold Mask.strain
    calc ∑ k : Fin N, ∑ a : Fin d, ∑ z : Bool, fderiv ℝ (w.u z) (x k) (Pi.single a 1) ^ 2
        ≤ ∑ k : Fin N, ∑ i : ι, ∑ a : Fin d, ∑ z : Bool,
            fderiv ℝ ((Corridor.mask hB (D i) R).u z) (x k) (Pi.single a 1) ^ 2 := Finset.sum_le_sum fun k _ => hgrad_le k
      _ = ∑ i : ι, (Corridor.mask hB (D i) R).strain x := Finset.sum_comm
      _ ≤ ∑ i : ι, m i * slopeCost d B_p := Finset.sum_le_sum fun i _ => strain_cost hB hR (hstrip i) x hx
      _ = (∑ i : ι, m i) * slopeCost d B_p := (Finset.sum_mul ..).symm

/-! ## Step 6: Quarter-scale smooth cutoff and piecewise-translation torus shift (`shiftTorus_canonical`) -/

def bumpQuarter (d : ℕ) : ContDiffBump (0 : Pt d) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

def smoothDistQuarter (D : Set (Pt d)) : Pt d → ℝ :=
  (bumpQuarter d).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun x => infDist x Dᶜ)

lemma smoothDistQuarter_smooth (D : Set (Pt d)) : ContDiff ℝ ∞ (smoothDistQuarter D) :=
  (bumpQuarter d).hasCompactSupport_normed.contDiff_convolution_left _
    (bumpQuarter d).contDiff_normed (lipschitz_infDist_pt Dᶜ).continuous.locallyIntegrable

lemma smoothDistQuarter_close (D : Set (Pt d)) (x : Pt d) :
    |smoothDistQuarter D x - infDist x Dᶜ| ≤ 1 / 4 := by
  rw [← Real.dist_eq]
  refine ContDiffBump.dist_normed_convolution_le (φ := bumpQuarter d)
    (lipschitz_infDist_pt Dᶜ).continuous.aestronglyMeasurable ?_
  intro y hy
  have h : dist y x < 1 / 4 := hy
  simpa using ((lipschitz_infDist_pt Dᶜ).dist_le_mul y x).trans (by simpa using h.le :
    ((1 : NNReal) : ℝ) * dist y x ≤ 1 / 4)

/-- Smooth indicator equal to `1` on `deep D R` (for `R ≥ 1`) and `0` on `Dᶜ`. -/
def sepCutoff (D : Set (Pt d)) (x : Pt d) : ℝ :=
  rise (2 * smoothDistQuarter D x - 1 / 2)

lemma sepCutoff_smooth (D : Set (Pt d)) : ContDiff ℝ ∞ (sepCutoff D) :=
  rise_smooth.comp ((contDiff_const.mul (smoothDistQuarter_smooth D)).sub contDiff_const)

lemma sepCutoff_one_nhds {D : Set (Pt d)} {R : ℝ} (hR : 1 ≤ R) {x : Pt d} (hx : x ∈ deep D R) :
    sepCutoff D =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
  have hgt : 1 < 2 * smoothDistQuarter D x - 1 / 2 := by
    have h1 := (abs_le.mp (smoothDistQuarter_close D x)).1
    change R < infDist x Dᶜ at hx; linarith
  filter_upwards [((contDiff_const.mul (smoothDistQuarter_smooth D)).sub contDiff_const).continuous.continuousAt.eventually
    (Ioi_mem_nhds hgt)] with y hy
  exact rise_one _ hy.le

lemma sepCutoff_zero_nhds {D₁ D₂ : Set (Pt d)} {R : ℝ} (hR : 1 ≤ R) (hdisj : Disjoint D₁ D₂)
    {x : Pt d} (hx : x ∈ deep D₂ R) :
    sepCutoff D₁ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
  have hball : Metric.ball x (1 / 2) ⊆ D₂ := fun y hy => by
    by_contra hnot
    have hd : dist x y < 1 / 2 := by rw [dist_comm]; exact hy
    have hinf := infDist_le_dist_of_mem (x := x) (show y ∈ D₂ᶜ from hnot)
    change R < infDist x D₂ᶜ at hx
    linarith
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
  have hy1 : y ∈ D₁ᶜ := fun h1 => Set.disjoint_left.mp hdisj h1 (hball hy)
  have h1 := (abs_le.mp (smoothDistQuarter_close D₁ y)).2
  rw [infDist_zero_of_mem hy1] at h1
  unfold sepCutoff; exact rise_zero _ (by linarith)

lemma smoothDistQuarter_lip (D : Set (Pt d)) : LipschitzWith 1 (smoothDistQuarter D) := by
  let f := fun x => infDist x Dᶜ
  let φ := bumpQuarter d
  let a := φ.normed volume
  have hi : Integrable a := φ.integrable_normed
  have he : ConvolutionExists a f (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right _
      hi.locallyIntegrable (lipschitz_infDist_pt Dᶜ).continuous
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm_sub]
  change ‖(a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - (a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y‖ ≤ _
  rw [convolution_def, convolution_def, ← integral_sub (he x).integrable (he y).integrable]
  refine (norm_integral_le_of_norm_le (hi.mul_const (dist x y)) ?_).trans_eq ?_
  · refine .of_forall fun z => ?_
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, ← mul_sub, norm_mul]
    have hz : 0 ≤ a z := φ.nonneg_normed z
    rw [Real.norm_of_nonneg hz, ← dist_eq_norm_sub]
    refine mul_le_mul_of_nonneg_left ?_ hz
    simpa [f] using (lipschitz_infDist_pt Dᶜ).dist_le_mul (x - z) (y - z)
  · rw [integral_mul_const, show ∫ z, a z = 1 from φ.integral_normed, one_mul]

lemma sepCutoff_zero_of_notMem {D : Set (Pt d)} {x : Pt d} (hx : x ∉ D) :
    sepCutoff D x = 0 := by
  have h1 := (abs_le.mp (smoothDistQuarter_close D x)).2
  rw [infDist_zero_of_mem (show x ∈ Dᶜ from hx)] at h1
  unfold sepCutoff; exact rise_zero _ (by linarith)

lemma sepCutoff_mem_Icc (D : Set (Pt d)) (x : Pt d) : sepCutoff D x ∈ Icc (0 : ℝ) 1 := by
  unfold sepCutoff rise
  have ht0 : 0 ≤ Real.smoothTransition (2 * smoothDistQuarter D x - 1 / 2) := Real.smoothTransition.nonneg _
  have ht1 : Real.smoothTransition (2 * smoothDistQuarter D x - 1 / 2) ≤ 1 := Real.smoothTransition.le_one _
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith), Real.sin_le_one _⟩

lemma sepCutoff_grad_le {B_p : ℝ} (hB : ProfileBound B_p) (D : Set (Pt d)) (x : Pt d) :
    ‖fderiv ℝ (sepCutoff D) x‖ ≤ 2 * B_p := by
  let g_fn : Pt d → ℝ := fun y => 2 * smoothDistQuarter D y - 1 / 2
  have hg_sm : ContDiff ℝ ∞ g_fn := (contDiff_const.mul (smoothDistQuarter_smooth D)).sub contDiff_const
  have hg_lip : LipschitzWith 2 g_fn := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    change |2 * smoothDistQuarter D a - 1 / 2 - (2 * smoothDistQuarter D b - 1 / 2)| ≤ 2 * dist a b
    have heq : 2 * smoothDistQuarter D a - 1 / 2 - (2 * smoothDistQuarter D b - 1 / 2) =
        2 * (smoothDistQuarter D a - smoothDistQuarter D b) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlip := (smoothDistQuarter_lip D).dist_le_mul a b
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
    linarith
  have hfd_g : ‖fderiv ℝ g_fn x‖ ≤ 2 := by
    simpa using norm_fderiv_le_of_lipschitz (x₀ := x) ℝ hg_lip
  have hcomp : fderiv ℝ (sepCutoff D) x = (fderiv ℝ rise (g_fn x)).comp (fderiv ℝ g_fn x) :=
    fderiv_comp x (rise_smooth.differentiable (by simp) (g_fn x)) (hg_sm.differentiable (by simp) x)
  rw [hcomp]
  have hr_bd : ‖fderiv ℝ rise (g_fn x)‖ ≤ B_p := by
    rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]
    simpa [Corridor.profile] using hB.2 true (g_fn x)
  calc ‖(fderiv ℝ rise (g_fn x)).comp (fderiv ℝ g_fn x)‖
      ≤ ‖fderiv ℝ rise (g_fn x)‖ * ‖fderiv ℝ g_fn x‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ B_p * 2 := mul_le_mul hr_bd hfd_g (norm_nonneg _) hB.1
    _ = 2 * B_p := mul_comm _ _

lemma memLp_finset_sum_aux {k : ℕ} {α E : Type*} [NormedAddCommGroup E] {s : Finset α}
    {f : α → Position d k → E} (hf : ∀ c ∈ s, MemLp (f c) 2 volume) :
    MemLp (fun x => ∑ c ∈ s, f c x) 2 volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MemLp.zero
  | insert a s ha ih =>
    have heq : (fun x => ∑ c ∈ insert a s, f c x) = fun x => f a x + ∑ c ∈ s, f c x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun c hc => hf c (Finset.mem_insert_of_mem hc))

/-- Finite sum of `Wave`s (linearity of weak derivatives and `MemLp 2`). -/
def waveSum {k m : ℕ} {ι : Type*} [Fintype ι] (φ : ι → Wave d k m) : Wave d k m where
  val σ x := ∑ c : ι, (φ c).val σ x
  grad σ i a x := ∑ c : ι, (φ c).grad σ i a x
  square σ := memLp_finset_sum_aux fun c _ => (φ c).square σ
  gradSquare σ i a := memLp_finset_sum_aux fun c _ => (φ c).gradSquare σ i a
  weak σ i a u hu huc := by
    have hint1 (c : ι) : Integrable (fun x => (φ c).grad σ i a x * (u x : ℂ)) := by
      have hcu : Continuous (fun x : Position d k => (u x : ℂ)) := Complex.continuous_ofReal.comp hu.continuous
      have hcs : HasCompactSupport (fun x : Position d k => (u x : ℂ)) := huc.comp_left Complex.ofReal_zero
      exact ((φ c).gradSquare σ i a).integrable_mul (hcu.memLp_of_hasCompactSupport hcs : MemLp _ 2 volume)
    have hint2 (c : ι) : Integrable (fun x => (φ c).val σ x * (↑(fderiv ℝ u x (Pi.single i (Pi.single a 1))) : ℂ)) := by
      have hcu : Continuous (fun x : Position d k => (↑(fderiv ℝ u x (Pi.single i (Pi.single a 1))) : ℂ)) :=
        Complex.continuous_ofReal.comp ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)
      have hcs : HasCompactSupport (fun x : Position d k => (↑(fderiv ℝ u x (Pi.single i (Pi.single a 1))) : ℂ)) :=
        HasCompactSupport.comp_left (g := fun (L : Position d k →L[ℝ] ℝ) => (L (Pi.single i (Pi.single a 1)) : ℂ))
          (huc.fderiv ℝ) (by simp)
      exact ((φ c).square σ).integrable_mul (hcu.memLp_of_hasCompactSupport hcs : MemLp _ 2 volume)
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum Finset.univ fun c _ => hint1 c,
      integral_finsetSum Finset.univ fun c _ => hint2 c, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => (φ c).weak σ i a u hu huc

/-- Invariance of `wrapPot g β γ ((ν : ℝ) * h)` under piecewise torus shift on separated deep orthants
whenever `1 ≤ γ * ((ν : ℝ) * h)`. -/
lemma wrapPot_shiftVec_eq [NeZero ν] (g : Gas d) {β γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    (hγL : 1 ≤ γ * ((ν : ℝ) * h)) {B : Finset (Block d ν)} {s : Block d ν}
    {σ₁ σ₂ : Fin d → Bool} {y₁ y₂ : Pt d}
    (hy1 : y₁ ∈ deep (region h (S_orth B s σ₁)) g.r)
    (hy2 : y₂ ∈ deep (region h (S_orth B s σ₂)) g.r) :
    let y₁' := y₁ + shiftVec ν h s σ₁
    let y₂' := y₂ + shiftVec ν h s σ₂
    (σ₁ ≠ σ₂ → g.r ≤ eucl (y₁ - y₂) ∧ g.r ≤ eucl (y₁' - y₂')) ∧
    wrapPot g β γ ((ν : ℝ) * h) (y₁' - y₂') = wrapPot g β γ ((ν : ℝ) * h) (y₁ - y₂) := by
  intro y₁' y₂'
  have hr0 : 0 ≤ g.r := zero_le_one.trans g.short.one_le
  have hL_pos : 0 < (ν : ℝ) * h := mul_pos (Nat.cast_pos.mpr (NeZero.pos ν)) hh
  have hmem_cube (σ : Fin d → Bool) (y : Pt d) (hy : y ∈ deep (region h (S_orth B s σ)) g.r) :
      (∀ a, y a ∈ Ico 0 ((ν : ℝ) * h)) ∧ (∀ a, (y + shiftVec ν h s σ) a ∈ Ico 0 ((ν : ℝ) * h)) := by
    have h1 := deep_sub _ hr0 hy
    obtain ⟨t, ht, hyb⟩ := mem_iUnion₂.mp h1
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    refine ⟨board_bounds hh (S_orth_sub_board B s σ) h1, fun a => ?_⟩
    have hsh := shift_box_mem hb hyb a (mem_univ a)
    simp only [torLift, mem_Ico, Int.cast_natCast] at hsh
    have hlt : ((b + s) a).val + 1 ≤ ν := (b + s) a |>.val_lt
    have hcast : (((b + s) a).val : ℝ) + 1 ≤ (ν : ℝ) := by exact_mod_cast hlt
    exact ⟨le_trans (by positivity) hsh.1, hsh.2.trans_le (by nlinarith)⟩
  have hc1 := hmem_cube σ₁ y₁ hy1
  have hc2 := hmem_cube σ₂ y₂ hy2
  have hapart_pair (hne : σ₁ ≠ σ₂) : g.r ≤ eucl (y₁ - y₂) ∧ g.r ≤ eucl (y₁' - y₂') := by
    refine ⟨deep_apart hr0 (region_disjoint hh (S_orth_disjoint B s hne)) y₁ hy1 y₂ hy2, ?_⟩
    have hsh_sub (σ : Fin d → Bool) :
        translated (deep (region h (S_orth B s σ)) g.r) (shiftVec ν h s σ) ⊆
        deep (region h (((orthB B s σ).image (· + s)).image torLift)) g.r := by
      intro z hz
      change z - shiftVec ν h s σ ∈ deep (region h (S_orth B s σ)) g.r at hz
      have hreg_eq : translated (region h (S_orth B s σ)) (shiftVec ν h s σ) ⊆
          region h (((orthB B s σ).image (· + s)).image torLift) := by
        intro w hw
        obtain ⟨t, ht, hwb⟩ := mem_iUnion₂.mp hw
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
        refine mem_iUnion₂.mpr ⟨torLift (b + s), Finset.mem_image.mpr ⟨b + s, Finset.mem_image.mpr ⟨b, hb, rfl⟩, rfl⟩, ?_⟩
        simpa [sub_add_cancel] using shift_box_mem hb hwb
      change g.r < infDist z (region h (((orthB B s σ).image (· + s)).image torLift))ᶜ
      have hinf_le : infDist (z - shiftVec ν h s σ) (region h (S_orth B s σ))ᶜ ≤
          infDist z (region h (((orthB B s σ).image (· + s)).image torLift))ᶜ := by
        have hne_c : (region h (((orthB B s σ).image (· + s)).image torLift))ᶜ.Nonempty :=
          board_ne g.dim hh (fun t ht => by
            obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ht
            exact Finset.mem_image.mpr ⟨fun a => ⟨(c a).val, (c a).val_lt⟩, Finset.mem_univ _, rfl⟩)
        refine (Metric.le_infDist hne_c).mpr fun w hw => ?_
        have hw' : w - shiftVec ν h s σ ∈ (region h (S_orth B s σ))ᶜ := fun hin => hw (hreg_eq hin)
        calc infDist (z - shiftVec ν h s σ) (region h (S_orth B s σ))ᶜ
            ≤ dist (z - shiftVec ν h s σ) (w - shiftVec ν h s σ) := infDist_le_dist_of_mem hw'
          _ = dist z w := by simp [dist_eq_norm_sub]
      exact lt_of_lt_of_le hz hinf_le
    have hdisj_sh : Disjoint (((orthB B s σ₁).image (· + s)).image torLift)
        (((orthB B s σ₂).image (· + s)).image torLift) := by
      refine Finset.disjoint_left.mpr fun t h1 h2 => ?_
      obtain ⟨c₁, hc1', rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b₁, hb1, rfl⟩ := Finset.mem_image.mp hc1'
      obtain ⟨c₂, hc2', heq⟩ := Finset.mem_image.mp h2
      obtain ⟨b₂, hb2, rfl⟩ := Finset.mem_image.mp hc2'
      have hc_eq : b₁ + s = b₂ + s := funext fun a => by
        have ha := congrFun heq a; simp only [torLift, Nat.cast_inj] at ha; exact (ZMod.val_injective ν) ha.symm
      exact Finset.disjoint_left.mp (orthB_disjoint B s hne) hb1 (add_right_cancel hc_eq ▸ hb2)
    exact deep_apart hr0 (region_disjoint hh hdisj_sh) y₁'
      (hsh_sub σ₁ (by simpa [translated, y₁'] using hy1))
      y₂' (hsh_sub σ₂ (by simpa [translated, y₂'] using hy2))
  refine ⟨hapart_pair, ?_⟩
  have hphi_eq : g.φ (y₁' - y₂') = g.φ (y₁ - y₂) := by
    by_cases hσ : σ₁ = σ₂
    · subst hσ; congr 1; simp [y₁', y₂']
    · rw [g.short.range _ (hapart_pair hσ).1, g.short.range _ (hapart_pair hσ).2]
  have hJ_eq : wrapJ g γ ((ν : ℝ) * h) (y₁' - y₂') = wrapJ g γ ((ν : ℝ) * h) (y₁ - y₂) := by
    let q : Site d := fun a =>
      if σ₁ a = σ₂ a then 0 else if σ₁ a = false then 1 else -1
    have hdiff_q (a : Fin d) : (y₁' - y₂') a = (y₁ - y₂) a + (q a : ℝ) * ((ν : ℝ) * h) := by
      simp only [y₁', y₂', q, shiftVec, Pi.sub_apply, Pi.add_apply]
      cases h1 : σ₁ a <;> cases h2 : σ₂ a <;> simp <;> ring
    have hout_zero (u : Pt d) (hu : ∀ a, |u a| < (ν : ℝ) * h) (m : Site d) (hm : ∃ a, 2 ≤ |m a|) :
        g.J (γ • (u + fun a => (m a : ℝ) * ((ν : ℝ) * h))) = 0 := by
      apply g.long.support
      intro hmem
      obtain ⟨a, ha⟩ := hm
      have hma := hmem a (mem_univ a)
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mem_Icc] at hma
      have hge2 : (2 : ℝ) ≤ |(m a : ℝ)| := by exact_mod_cast ha
      have hbig : (ν : ℝ) * h < |u a + (m a : ℝ) * ((ν : ℝ) * h)| := by
        have : 2 * ((ν : ℝ) * h) ≤ |(m a : ℝ)| * ((ν : ℝ) * h) := mul_le_mul_of_nonneg_right hge2 hL_pos.le
        have : |u a| < (ν : ℝ) * h := hu a
        have htri2 := abs_sub_abs_le_abs_add ((m a : ℝ) * ((ν : ℝ) * h)) (u a)
        rw [add_comm, abs_mul, abs_of_pos hL_pos] at htri2
        linarith
      have hγbig : 1 < |γ * (u a + (m a : ℝ) * ((ν : ℝ) * h))| := by
        rw [abs_mul, abs_of_pos hγ]
        nlinarith [mul_lt_mul_of_pos_left hbig hγ]
      have hle1 : |γ * (u a + (m a : ℝ) * ((ν : ℝ) * h))| ≤ 1 := abs_le.mpr hma
      linarith
    have hu_lt (a : Fin d) : |(y₁ - y₂) a| < (ν : ℝ) * h := by
      rw [abs_lt]; simp only [Pi.sub_apply]; constructor <;> linarith [(hc1.1 a).1, (hc1.1 a).2, (hc2.1 a).1, (hc2.1 a).2]
    have hu'_lt (a : Fin d) : |(y₁' - y₂') a| < (ν : ℝ) * h := by
      rw [abs_lt]; simp only [Pi.sub_apply]; constructor <;> linarith [(hc1.2 a).1, (hc1.2 a).2, (hc2.2 a).1, (hc2.2 a).2]
    have heq_rad2 (u : Pt d) (hu : ∀ a, |u a| < (ν : ℝ) * h) (r0 : ℕ) (hr1 : 1 ≤ r0) :
        ∑ k ∈ radiusSet d 1, g.J (γ • (u + fun a => (k a : ℝ) * ((ν : ℝ) * h))) =
        ∑ k ∈ radiusSet d r0, g.J (γ • (u + fun a => (k a : ℝ) * ((ν : ℝ) * h))) := by
      refine Finset.sum_subset (fun k hk => mem_radius.mpr fun a => (mem_radius.mp hk a).trans (by exact_mod_cast hr1))
        fun k _ hnot => ?_
      apply hout_zero u hu k
      rw [mem_radius] at hnot; push Not at hnot
      obtain ⟨a, ha⟩ := hnot; exact ⟨a, by omega⟩
    unfold wrapJ
    have hshift_sum : ∑ k ∈ radiusSet d 1, g.J (γ • ((y₁' - y₂') + fun a => (k a : ℝ) * ((ν : ℝ) * h))) =
        ∑ m ∈ (radiusSet d 1).image (· + q), g.J (γ • ((y₁ - y₂) + fun a => (m a : ℝ) * ((ν : ℝ) * h))) := by
      rw [Finset.sum_image fun k₁ _ k₂ _ h => add_right_cancel h]
      refine Finset.sum_congr rfl fun k _ => congrArg g.J (congrArg (γ • ·) (funext fun a => ?_))
      simp only [Pi.add_apply, hdiff_q a, Int.cast_add]; ring
    rw [hshift_sum]
    have hsub2 : (radiusSet d 1).image (· + q) ⊆ radiusSet d 2 := by
      intro m hm; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
      rw [mem_radius]; intro a
      have hk1 := abs_le.mp (mem_radius.mp hk a)
      have hq1 : |q a| ≤ 1 := by unfold q; split_ifs <;> norm_num
      have hq2 := abs_le.mp hq1
      simp only [Pi.add_apply]; rw [abs_le]; constructor <;> omega
    have hto2 : ∑ m ∈ (radiusSet d 1).image (· + q), g.J (γ • ((y₁ - y₂) + fun a => (m a : ℝ) * ((ν : ℝ) * h))) =
        ∑ m ∈ radiusSet d 2, g.J (γ • ((y₁ - y₂) + fun a => (m a : ℝ) * ((ν : ℝ) * h))) := by
      refine Finset.sum_subset hsub2 fun m _ hnot => ?_
      have hmq : ∃ a, 2 ≤ |(m - q) a| := by
        by_contra! hlt
        apply hnot; refine Finset.mem_image.mpr ⟨m - q, mem_radius.mpr fun a => ?_, sub_add_cancel m q⟩
        have := hlt a; omega
      have heq_u : (y₁ - y₂) + (fun a => (m a : ℝ) * ((ν : ℝ) * h)) =
          (y₁' - y₂') + (fun a => ((m - q) a : ℝ) * ((ν : ℝ) * h)) := funext fun a => by
        simp only [Pi.add_apply, Pi.sub_apply, hdiff_q a, Int.cast_sub]; ring
      rw [heq_u]
      exact hout_zero (y₁' - y₂') hu'_lt (m - q) hmq
    rw [hto2, ← heq_rad2 (y₁ - y₂) hu_lt 2 (by norm_num)]
  unfold wrapPot; rw [hphi_eq, hJ_eq]

private lemma finset_prod_le_one_aux {α : Type*} (s : Finset α) (f : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_le_one₀ (h1 a (Finset.mem_insert_self a s))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))

/-- Existence of the piecewise-translation torus-shift operator on `Sector g k`
mapping `E = ⋃ σ, deep (region h (S_orth B s σ)) g.r` to
`E' = ⋃ σ, translated (deep (region h (S_orth B s σ)) g.r) (shiftVec ν h s σ)`,
preserving normalization, overlaps, wrapped-Kac pair energy, shifted block counts,
and not increasing kinetic energy. -/
lemma exists_shiftTorus_map [NeZero ν] {g : Gas d} {β γ h : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 < γ) (hh : 0 < h) (hγL : 1 ≤ γ * ((ν : ℝ) * h))
    (B : Finset (Block d ν)) (s : Block d ν) (k : ℕ) :
    let E := ⋃ σ : Fin d → Bool, deep (region h (S_orth B s σ)) g.r
    let E' := ⋃ σ : Fin d → Bool, translated (deep (region h (S_orth B s σ)) g.r) (shiftVec ν h s σ)
    ∃ T : Sector g k → Sector g k,
      (∀ ψ, g.normalized E ψ → g.normalized E' (T ψ)) ∧
      (∀ ψ₁ ψ₂, g.normalized E ψ₁ → g.normalized E ψ₂ → (T ψ₁).overlap (T ψ₂) = ψ₁.overlap ψ₂) ∧
      (∀ ψ, g.normalized E ψ → (T ψ).kinetic ≤ ψ.kinetic) ∧
      (∀ ψ, g.normalized E ψ → (T ψ).pair (wrapPot g β γ ((ν : ℝ) * h)) = ψ.pair (wrapPot g β γ ((ν : ℝ) * h))) ∧
      (∀ ψ, g.normalized E ψ → ∀ b : Block d ν,
        Tensor.observed (T ψ) (unitCell h (fun a => ⟨((b + s) a).val, ((b + s) a).val_lt⟩)) =
        Tensor.observed ψ (unitCell h (fun a => ⟨(b a).val, (b a).val_lt⟩))) := by
  classical
  intro E E'
  obtain ⟨B_p, hB⟩ := profile_bound
  have hr0 : 0 ≤ g.r := zero_le_one.trans g.short.one_le
  have hr1 : 1 ≤ g.r := g.short.one_le
  let D : (Fin d → Bool) → Set (Pt d) := fun σ => region h (S_orth B s σ)
  have hD_disj : ∀ σ₁ σ₂, σ₁ ≠ σ₂ → Disjoint (D σ₁) (D σ₂) := fun σ₁ σ₂ hne =>
    region_disjoint hh (S_orth_disjoint B s hne)
  have hD'_disj : ∀ σ₁ σ₂, σ₁ ≠ σ₂ →
      Disjoint (translated (D σ₁) (shiftVec ν h s σ₁)) (translated (D σ₂) (shiftVec ν h s σ₂)) := by
    intro σ₁ σ₂ hne
    refine Set.disjoint_left.mpr fun z h1 h2 => ?_
    obtain ⟨t₁, ht1, hz1⟩ := mem_iUnion₂.mp h1
    obtain ⟨b₁, hb1, rfl⟩ := Finset.mem_image.mp ht1
    obtain ⟨t₂, ht2, hz2⟩ := mem_iUnion₂.mp h2
    obtain ⟨b₂, hb2, rfl⟩ := Finset.mem_image.mp ht2
    have hsh1 := shift_box_mem hb1 hz1
    have hsh2 := shift_box_mem hb2 hz2
    simp only [sub_add_cancel] at hsh1 hsh2
    have heq := ((mem_box hh).mp hsh1).symm.trans ((mem_box hh).mp hsh2)
    have hb_eq : b₁ + s = b₂ + s := funext fun a => by
      have ha := congrFun heq a; simp only [torLift, Nat.cast_inj] at ha; exact (ZMod.val_injective ν) ha
    exact Finset.disjoint_left.mp (orthB_disjoint B s hne) hb1 (add_right_cancel hb_eq ▸ hb2)
  let η (c : Fin k → (Fin d → Bool)) : Position d k → ℝ :=
    fun y => ∏ j : Fin k, sepCutoff (D (c j)) (y j)
  have hη_mult (c : Fin k → (Fin d → Bool)) : Multiplier (η c) 1 (k * (2 * B_p)) := by
    refine ⟨contDiff_finset_prod_aux Finset.univ (fun j (y : Position d k) => sepCutoff (D (c j)) (y j))
        fun j _ => (sepCutoff_smooth (D (c j))).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Pt d) j).contDiff,
      fun y => ?_, fun y => ?_⟩
    · have h01 : 0 ≤ η c y ∧ η c y ≤ 1 :=
        ⟨Finset.prod_nonneg fun j _ => (sepCutoff_mem_Icc (D (c j)) (y j)).1,
         finset_prod_le_one_aux Finset.univ (fun j => sepCutoff (D (c j)) (y j))
           (fun j _ => (sepCutoff_mem_Icc (D (c j)) (y j)).1)
           (fun j _ => (sepCutoff_mem_Icc (D (c j)) (y j)).2)⟩
      rw [abs_of_nonneg h01.1]; exact h01.2
    · have hfd := fderiv_finset_prod_aux (Finset.univ : Finset (Fin k))
        (fun j (y : Position d k) => sepCutoff (D (c j)) (y j)) y
        (fun j _ => ((sepCutoff_smooth (D (c j))).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Pt d) j).contDiff).differentiable (by simp) y)
      rw [show η c = fun y => ∏ j ∈ Finset.univ, sepCutoff (D (c j)) (y j) from rfl, hfd]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j : Fin k, ‖(∏ i ∈ Finset.univ.erase j, sepCutoff (D (c i)) (y i)) •
            fderiv ℝ (fun y : Position d k => sepCutoff (D (c j)) (y j)) y‖
          ≤ ∑ _j : Fin k, (2 * B_p) := Finset.sum_le_sum fun j _ => by
            rw [norm_smul, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (sepCutoff_mem_Icc _ _).1)]
            have hp1 : ∏ i ∈ Finset.univ.erase j, sepCutoff (D (c i)) (y i) ≤ 1 :=
              finset_prod_le_one_aux (Finset.univ.erase j) (fun i => sepCutoff (D (c i)) (y i))
                (fun i _ => (sepCutoff_mem_Icc _ _).1) (fun i _ => (sepCutoff_mem_Icc _ _).2)
            have hcomp : fderiv ℝ (fun y : Position d k => sepCutoff (D (c j)) (y j)) y =
                (fderiv ℝ (sepCutoff (D (c j))) (y j)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Pt d) j) := by
              rw [show (fun y : Position d k => sepCutoff (D (c j)) (y j)) =
                  sepCutoff (D (c j)) ∘ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Pt d) j) from rfl,
                fderiv_comp y ((sepCutoff_smooth _).differentiable (by simp) (y j))
                  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Pt d) j).differentiableAt,
                ContinuousLinearMap.fderiv]; rfl
            rw [hcomp]
            have hproj1 : ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Pt d) j‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact norm_le_pi_norm v j
            have hnorm_j : ‖(fderiv ℝ (sepCutoff (D (c j))) (y j)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Pt d) j)‖ ≤ 2 * B_p :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_of_le_one_right (norm_nonneg _) hproj1 |>.trans
                  (sepCutoff_grad_le hB (D (c j)) (y j)))
            exact mul_le_of_le_one_left (norm_nonneg _) hp1 |>.trans hnorm_j
        _ = (k : ℝ) * (2 * B_p) := by simp
  let b_vec (c : Fin k → (Fin d → Bool)) : Position d k := fun j => shiftVec ν h s (c j)
  let T (ψ : Sector g k) : Sector g k :=
    waveSum fun c : Fin k → (Fin d → Bool) => (Truncate.mulSmooth ψ (hη_mult c)).shift (b_vec c)
  have hη_supp (c : Fin k → (Fin d → Bool)) (y : Position d k) (h : η c y ≠ 0) (j : Fin k) : y j ∈ D (c j) := by
    by_contra hnot
    exact h (Finset.prod_eq_zero (Finset.mem_univ j) (sepCutoff_zero_of_notMem hnot))
  have hη_val (c : Fin k → (Fin d → Bool)) (y : Position d k) (hy : ∀ j, y j ∈ ⋃ σ, deep (D σ) g.r) :
      η c y = (if ∀ j, y j ∈ deep (D (c j)) g.r then 1 else 0) ∧ fderiv ℝ (η c) y = 0 := by
    have hloc : η c =ᶠ[𝓝 y] fun _ => if ∀ j, y j ∈ deep (D (c j)) g.r then (1 : ℝ) else 0 := by
      by_cases hc : ∀ j, y j ∈ deep (D (c j)) g.r
      · rw [ite_eq_left hc]
        have hall : ∀ᶠ z in 𝓝 y, ∀ j ∈ (Finset.univ : Finset (Fin k)), sepCutoff (D (c j)) (z j) = 1 :=
          eventually_all_finset_aux fun j _ =>
            (continuous_apply j).continuousAt.eventually (sepCutoff_one_nhds hr1 (hc j))
        filter_upwards [hall] with z hz; exact Finset.prod_eq_one fun j hj => hz j hj
      · rw [ite_eq_right hc]; push Not at hc
        obtain ⟨j₀, hj₀⟩ := hc
        obtain ⟨σ₀, hσ₀⟩ := mem_iUnion.mp (hy j₀)
        have hne : c j₀ ≠ σ₀ := fun h => hj₀ (h ▸ hσ₀)
        have h0 : ∀ᶠ z in 𝓝 y, sepCutoff (D (c j₀)) (z j₀) = 0 :=
          (continuous_apply j₀).continuousAt.eventually (sepCutoff_zero_nhds hr1 (hD_disj _ _ hne) hσ₀)
        filter_upwards [h0] with z hz; exact Finset.prod_eq_zero (Finset.mem_univ j₀) hz
    exact ⟨hloc.eq_of_nhds, by rw [hloc.fderiv_eq, fderiv_const_apply]⟩
  have hnorm_sq_split (ψ : Sector g k) (σ) (y : Position d k) :
      ‖(T ψ).val σ y‖ ^ 2 = ∑ c : Fin k → (Fin d → Bool),
        ‖((Truncate.mulSmooth ψ (hη_mult c)).shift (b_vec c)).val σ y‖ ^ 2 := by
    change ‖∑ c, _‖ ^ 2 = _
    by_cases hex : ∃ c₀, η c₀ (y - b_vec c₀) ≠ 0
    · obtain ⟨c₀, hc₀⟩ := hex
      have hother (c : Fin k → (Fin d → Bool)) (hne : c ≠ c₀) : η c (y - b_vec c) = 0 := by
        by_contra hc
        obtain ⟨j, hj⟩ : ∃ j, c j ≠ c₀ j := by by_contra! hall; exact hne (funext hall)
        exact Set.disjoint_left.mp (hD'_disj _ _ hj) (hη_supp c _ hc j) (hη_supp c₀ _ hc₀ j)
      rw [Finset.sum_eq_single c₀ (fun c _ hne => by simp [Wave.shift, Truncate.mulSmooth, hother c hne]) (by simp),
        Finset.sum_eq_single c₀ (fun c _ hne => by simp [Wave.shift, Truncate.mulSmooth, hother c hne]) (by simp)]
    · push Not at hex; simp [Wave.shift, Truncate.mulSmooth, hex]
  have hoverlap (ψ₁ ψ₂ : Sector g k) (h₁ : g.normalized (⋃ σ, deep (D σ) g.r) ψ₁)
      (h₂ : g.normalized (⋃ σ, deep (D σ) g.r) ψ₂) :
      (T ψ₁).overlap (T ψ₂) = ψ₁.overlap ψ₂ := by
    unfold Wave.overlap
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hpt (y : Position d k) :
        starRingEnd ℂ ((T ψ₁).val σ y) * (T ψ₂).val σ y =
        ∑ c : Fin k → (Fin d → Bool),
          starRingEnd ℂ (((Truncate.mulSmooth ψ₁ (hη_mult c)).shift (b_vec c)).val σ y) *
            ((Truncate.mulSmooth ψ₂ (hη_mult c)).shift (b_vec c)).val σ y := by
      change starRingEnd ℂ (∑ c, _) * (∑ c, _) = _
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single c₁]
      · intro c₂ _ hne
        by_cases h0 : ((Truncate.mulSmooth ψ₁ (hη_mult c₁)).shift (b_vec c₁)).val σ y = 0
        · simp [h0]
        · have hη1 : η c₁ (y - b_vec c₁) ≠ 0 := fun hz => h0 (by simp [Wave.shift, Truncate.mulSmooth, hz])
          have hη2 : η c₂ (y - b_vec c₂) = 0 := by
            by_contra h2
            obtain ⟨j, hj⟩ : ∃ j, c₁ j ≠ c₂ j := by by_contra! hall; exact hne (funext hall).symm
            exact Set.disjoint_left.mp (hD'_disj _ _ hj) (hη_supp c₁ _ hη1 j) (hη_supp c₂ _ h2 j)
          simp [Wave.shift, Truncate.mulSmooth, hη2]
      · simp
    have hmem_conj (φ : Sector g k) : MemLp (fun y => starRingEnd ℂ (φ.val σ y)) 2 volume :=
      (φ.square σ).mono (Complex.continuous_conj.comp_aestronglyMeasurable (φ.square σ).aestronglyMeasurable)
        (.of_forall fun y => by simp)
    have hint_c (c : Fin k → (Fin d → Bool)) :
        Integrable (fun y => starRingEnd ℂ (((Truncate.mulSmooth ψ₁ (hη_mult c)).shift (b_vec c)).val σ y) *
          ((Truncate.mulSmooth ψ₂ (hη_mult c)).shift (b_vec c)).val σ y) :=
      (hmem_conj ((Truncate.mulSmooth ψ₁ (hη_mult c)).shift (b_vec c))).integrable_mul
        (((Truncate.mulSmooth ψ₂ (hη_mult c)).shift (b_vec c)).square σ)
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun c _ => hint_c c]
    have htr (c : Fin k → (Fin d → Bool)) :
        ∫ y, starRingEnd ℂ (((Truncate.mulSmooth ψ₁ (hη_mult c)).shift (b_vec c)).val σ y) *
          ((Truncate.mulSmooth ψ₂ (hη_mult c)).shift (b_vec c)).val σ y =
        ∫ y, (η c y ^ 2 : ℂ) * (starRingEnd ℂ (ψ₁.val σ y) * ψ₂.val σ y) := by
      rw [show (fun y => starRingEnd ℂ (((Truncate.mulSmooth ψ₁ (hη_mult c)).shift (b_vec c)).val σ y) *
          ((Truncate.mulSmooth ψ₂ (hη_mult c)).shift (b_vec c)).val σ y) =
          fun y => starRingEnd ℂ ((Truncate.mulSmooth ψ₁ (hη_mult c)).val σ (y - b_vec c)) *
            (Truncate.mulSmooth ψ₂ (hη_mult c)).val σ (y - b_vec c) from rfl,
        integral_sub_right_eq_self (μ := volume)
        (fun y => starRingEnd ℂ ((Truncate.mulSmooth ψ₁ (hη_mult c)).val σ y) *
          (Truncate.mulSmooth ψ₂ (hη_mult c)).val σ y) (b_vec c)]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [Truncate.mulSmooth, map_mul, Complex.conj_ofReal]; ring
    simp_rw [htr]
    rw [← integral_finsetSum Finset.univ fun c _ => by
      have h1 := (hmem_conj (Truncate.mulSmooth ψ₁ (hη_mult c))).integrable_mul ((Truncate.mulSmooth ψ₂ (hη_mult c)).square σ)
      exact h1.congr (.of_forall fun y => by simp only [Pi.mul_apply, Truncate.mulSmooth, map_mul, Complex.conj_ofReal]; ring)]
    refine integral_congr_ae ?_
    filter_upwards [h₁.2.1 σ, h₂.2.1 σ] with y hy1 hy2
    by_cases h0 : ψ₁.val σ y = 0 ∨ ψ₂.val σ y = 0
    · rcases h0 with h0 | h0 <;> simp [h0]
    · push Not at h0
      have hmem := (hy1 h0.1).2
      rw [← Finset.sum_mul]
      have hsum1 : ∑ c : Fin k → (Fin d → Bool), (η c y ^ 2 : ℂ) = 1 := by
        choose c₀ hc₀ using fun j => mem_iUnion.mp (hmem j)
        rw [Finset.sum_eq_single c₀]
        · rw [(hη_val c₀ y hmem).1, ite_eq_left hc₀]; simp
        · intro c _ hne
          have hnot : ¬ ∀ j, y j ∈ deep (D (c j)) g.r := fun hall => hne (funext fun j => by
            by_contra hneq; exact Set.disjoint_left.mp (hD_disj _ _ hneq)
              (deep_sub _ hr0 (hall j)) (deep_sub _ hr0 (hc₀ j)))
          rw [(hη_val c y hmem).1, ite_eq_right hnot]; simp
        · simp
      rw [hsum1, one_mul]
  have hnorm (ψ : Sector g k) (hψ : g.normalized (⋃ σ, deep (D σ) g.r) ψ) : g.normalized E' (T ψ) := by
    refine ⟨?_, fun σ => ?_, fun π σ => ?_⟩
    · have h1 := hoverlap ψ ψ hψ hψ
      rw [Canonical.self_overlap, Canonical.self_overlap, hψ.1] at h1; exact_mod_cast h1
    · have hae_all : ∀ᵐ y, ∀ c : Fin k → (Fin d → Bool),
          ψ.val σ (y - b_vec c) ≠ 0 → separated (y - b_vec c) ∧ ∀ j, (y - b_vec c) j ∈ ⋃ a, deep (D a) g.r := by
        rw [ae_all_iff]; intro c
        exact (measurePreserving_sub_right volume (b_vec c)).quasiMeasurePreserving.ae (hψ.2.1 σ)
      filter_upwards [hae_all] with y hy hne
      obtain ⟨c, hc⟩ : ∃ c, ((Truncate.mulSmooth ψ (hη_mult c)).shift (b_vec c)).val σ y ≠ 0 := by
        by_contra! hall; exact hne (Finset.sum_eq_zero fun c _ => hall c)
      have hψne : ψ.val σ (y - b_vec c) ≠ 0 := fun hz => hc (by simp [Wave.shift, Truncate.mulSmooth, hz])
      have hηne : η c (y - b_vec c) ≠ 0 := fun hz => hc (by simp [Wave.shift, Truncate.mulSmooth, hz])
      obtain ⟨hsep, hmem⟩ := hy c hψne
      have hdeep : ∀ j, (y - b_vec c) j ∈ deep (D (c j)) g.r := by
        have h1 := (hη_val c (y - b_vec c) hmem).1
        by_contra hnot; rw [ite_eq_right hnot] at h1; exact hηne h1
      refine ⟨fun i j hij => ?_, fun j => mem_iUnion.mpr ⟨c j, hdeep j⟩⟩
      by_cases hceq : c i = c j
      · have hdiff : y i - y j = (y - b_vec c) i - (y - b_vec c) j := by simp [b_vec, hceq]
        rw [hdiff]; exact hsep i j hij
      · have h1 := (wrapPot_shiftVec_eq (β := β) g hγ hh hγL (hdeep i) (hdeep j)).1 hceq |>.2
        simp only [Pi.sub_apply, b_vec, sub_add_cancel] at h1
        exact hr1.trans h1
    · have hae_all : ∀ᵐ y, ∀ c : Fin k → (Fin d → Bool),
          ψ.val (spinIndex g k (σ ∘ π)) ((y - b_vec (c ∘ π.symm)) ∘ π) =
            g.statistics.character π * ψ.val (spinIndex g k σ) (y - b_vec (c ∘ π.symm)) := by
        rw [ae_all_iff]; intro c
        exact (measurePreserving_sub_right volume (b_vec (c ∘ π.symm))).quasiMeasurePreserving.ae (hψ.2.2 π σ)
      filter_upwards [hae_all] with y hy
      change ∑ c, _ = g.statistics.character π * ∑ c, _
      rw [Finset.mul_sum]
      refine Finset.sum_equiv (Equiv.arrowCongr π (Equiv.refl _)) (fun _ => by simp) fun c _ => ?_
      have hc_img : Equiv.arrowCongr π (Equiv.refl (Fin d → Bool)) c = c ∘ π.symm := rfl
      have hsub_eq : y ∘ π - b_vec c = (y - b_vec (c ∘ π.symm)) ∘ π := funext fun j => by
        simp [b_vec, Function.comp_apply]
      have hη_eq : η c ((y - b_vec (c ∘ π.symm)) ∘ π) = η (c ∘ π.symm) (y - b_vec (c ∘ π.symm)) := by
        unfold η
        refine (Finset.prod_congr rfl fun j _ => ?_).trans
          (Equiv.prod_comp π fun j => sepCutoff (D (c (π.symm j))) ((y - b_vec (c ∘ π.symm)) j))
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
      have hhy := hy c
      rw [hc_img]
      change (η c (y ∘ π - b_vec c) : ℂ) * ψ.val (spinIndex g k (σ ∘ π)) (y ∘ π - b_vec c) =
        g.statistics.character π * ((η (c ∘ π.symm) (y - b_vec (c ∘ π.symm)) : ℂ) *
          ψ.val (spinIndex g k σ) (y - b_vec (c ∘ π.symm)))
      rw [hsub_eq, hη_eq, hhy]; ring
  have hkin_le (ψ : Sector g k) (hψ : g.normalized (⋃ σ, deep (D σ) g.r) ψ) :
      (T ψ).kinetic ≤ ψ.kinetic := by
    unfold Wave.kinetic
    refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => ?_
    have hgrad_pt : ∀ᵐ y, ‖(T ψ).grad σ i a y‖ ^ 2 =
        ∑ c : Fin k → (Fin d → Bool),
          ‖((Truncate.mulSmooth ψ (hη_mult c)).shift (b_vec c)).grad σ i a y‖ ^ 2 := by
      have hae_all : ∀ᵐ y, ∀ c : Fin k → (Fin d → Bool),
          ψ.val σ (y - b_vec c) ≠ 0 → ∀ j, (y - b_vec c) j ∈ ⋃ b, deep (D b) g.r := by
        rw [ae_all_iff]; intro c
        exact (measurePreserving_sub_right volume (b_vec c)).quasiMeasurePreserving.ae
          ((hψ.2.1 σ).mono fun _ hy hne => (hy hne).2)
      filter_upwards [hae_all] with y hy
      have hgrad_c (c : Fin k → (Fin d → Bool)) :
          ((Truncate.mulSmooth ψ (hη_mult c)).shift (b_vec c)).grad σ i a y =
          (η c (y - b_vec c) : ℂ) * ψ.grad σ i a (y - b_vec c) := by
        change (η c (y - b_vec c) : ℂ) * ψ.grad σ i a (y - b_vec c) +
          (fderiv ℝ (η c) (y - b_vec c) (dir i a) : ℂ) * ψ.val σ (y - b_vec c) = _
        by_cases h0 : ψ.val σ (y - b_vec c) = 0
        · simp [h0]
        · rw [(hη_val c _ (hy c h0)).2]; simp
      change ‖∑ c, _‖ ^ 2 = _
      simp_rw [hgrad_c]
      by_cases hex : ∃ c₀, η c₀ (y - b_vec c₀) ≠ 0
      · obtain ⟨c₀, hc₀⟩ := hex
        have hother (c : Fin k → (Fin d → Bool)) (hne : c ≠ c₀) : η c (y - b_vec c) = 0 := by
          by_contra hc
          obtain ⟨j, hj⟩ : ∃ j, c j ≠ c₀ j := by by_contra! hall; exact hne (funext hall)
          exact Set.disjoint_left.mp (hD'_disj _ _ hj) (hη_supp c _ hc j) (hη_supp c₀ _ hc₀ j)
        rw [Finset.sum_eq_single c₀ (fun c _ hne => by simp [hother c hne]) (by simp),
          Finset.sum_eq_single c₀ (fun c _ hne => by simp [hother c hne]) (by simp)]
      · push Not at hex; simp [hex]
    rw [integral_congr_ae hgrad_pt,
      integral_finsetSum Finset.univ fun c _ =>
        (((Truncate.mulSmooth ψ (hη_mult c)).shift (b_vec c)).gradSquare σ i a).norm.integrable_sq]
    have htr (c : Fin k → (Fin d → Bool)) :
        ∫ y, ‖((Truncate.mulSmooth ψ (hη_mult c)).shift (b_vec c)).grad σ i a y‖ ^ 2 =
        ∫ y, (η c y) ^ 2 * ‖ψ.grad σ i a y‖ ^ 2 := by
      rw [show (fun y => ‖((Truncate.mulSmooth ψ (hη_mult c)).shift (b_vec c)).grad σ i a y‖ ^ 2) =
          fun y => ‖(Truncate.mulSmooth ψ (hη_mult c)).grad σ i a (y - b_vec c)‖ ^ 2 from rfl,
        integral_sub_right_eq_self (μ := volume)
        (fun y => ‖(Truncate.mulSmooth ψ (hη_mult c)).grad σ i a y‖ ^ 2) (b_vec c)]
      refine integral_congr_ae ?_
      filter_upwards [hψ.2.1 σ] with y hy
      change ‖(η c y : ℂ) * ψ.grad σ i a y + (fderiv ℝ (η c) y (dir i a) : ℂ) * ψ.val σ y‖ ^ 2 = _
      have hfd0 : (fderiv ℝ (η c) y (dir i a) : ℂ) * ψ.val σ y = 0 := by
        by_cases h0 : ψ.val σ y = 0; · simp [h0]
        rw [(hη_val c y (hy h0).2).2]; simp
      rw [hfd0, add_zero, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    simp_rw [htr]
    have hint_c (c : Fin k → (Fin d → Bool)) : Integrable (fun y => (η c y) ^ 2 * ‖ψ.grad σ i a y‖ ^ 2) :=
      ((ψ.gradSquare σ i a).norm.integrable_sq).bdd_mul
        ((hη_mult c).smooth.continuous.pow 2).aestronglyMeasurable
        (.of_forall fun y => by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) ((hη_mult c).bound y))
    rw [← integral_finsetSum Finset.univ fun c _ => hint_c c]
    refine integral_mono_ae (integrable_finsetSum Finset.univ fun c _ => hint_c c)
      ((ψ.gradSquare σ i a).norm.integrable_sq) (.of_forall fun y => ?_)
    dsimp only; rw [← Finset.sum_mul]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    by_cases hex : ∃ c₀, η c₀ y ≠ 0
    · obtain ⟨c₀, hc₀⟩ := hex
      have hother (c : Fin k → (Fin d → Bool)) (hne : c ≠ c₀) : η c y = 0 := by
        by_contra hc
        obtain ⟨j, hj⟩ : ∃ j, c j ≠ c₀ j := by by_contra! hall; exact hne (funext hall)
        exact Set.disjoint_left.mp (hD_disj _ _ hj) (hη_supp c _ hc j) (hη_supp c₀ _ hc₀ j)
      rw [Finset.sum_eq_single c₀ (fun c _ hne => by simp [hother c hne]) (by simp), ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) ((hη_mult c₀).bound y)
    · push Not at hex; simp [hex]
  have hpair_eq (ψ : Sector g k) (hψ : g.normalized (⋃ σ, deep (D σ) g.r) ψ) :
      (T ψ).pair (wrapPot g β γ ((ν : ℝ) * h)) = ψ.pair (wrapPot g β γ ((ν : ℝ) * h)) := by
    have hv := wrapPot_short g hβ hγ (mul_pos (Nat.cast_pos.mpr (NeZero.pos ν)) hh)
    unfold Wave.pair
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp_rw [hnorm_sq_split, Finset.mul_sum]
    have hint_c (c : Fin k → (Fin d → Bool)) :
        Integrable (fun y => interaction (wrapPot g β γ ((ν : ℝ) * h)) y *
          ‖((Truncate.mulSmooth ψ (hη_mult c)).shift (b_vec c)).val σ y‖ ^ 2) := by
      have hnt := Tensor.integrable_of_bounded hv.measurable hv.bounded (hnorm ψ hψ) σ
      refine hnt.norm.mono' ?_ (.of_forall fun y => ?_)
      · exact (Localization.measurable_interaction hv.measurable).aestronglyMeasurable.mul
            ((((Truncate.mulSmooth ψ (hη_mult c)).shift (b_vec c)).square σ).aestronglyMeasurable.norm.pow 2)
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (sq_nonneg ‖((Truncate.mulSmooth ψ (hη_mult c)).shift (b_vec c)).val σ y‖),
          abs_of_nonneg (sq_nonneg ‖(T ψ).val σ y‖)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [hnorm_sq_split]
        exact Finset.single_le_sum (f := fun c' => ‖((Truncate.mulSmooth ψ (hη_mult c')).shift (b_vec c')).val σ y‖ ^ 2)
          (fun c' _ => sq_nonneg _) (Finset.mem_univ c)
    rw [integral_finsetSum Finset.univ fun c _ => hint_c c]
    have htr (c : Fin k → (Fin d → Bool)) :
        ∫ y, interaction (wrapPot g β γ ((ν : ℝ) * h)) y *
          ‖((Truncate.mulSmooth ψ (hη_mult c)).shift (b_vec c)).val σ y‖ ^ 2 =
        ∫ y, (η c y) ^ 2 * (interaction (wrapPot g β γ ((ν : ℝ) * h)) y * ‖ψ.val σ y‖ ^ 2) := by
      rw [← integral_add_right_eq_self (μ := volume)
        (fun y => interaction (wrapPot g β γ ((ν : ℝ) * h)) y *
          ‖((Truncate.mulSmooth ψ (hη_mult c)).shift (b_vec c)).val σ y‖ ^ 2) (b_vec c)]
      refine integral_congr_ae ?_
      filter_upwards [hψ.2.1 σ] with y hy
      simp only [Wave.shift, add_sub_cancel_right, Truncate.mulSmooth, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
      by_cases h0 : ψ.val σ y = 0 ∨ η c y = 0
      · rcases h0 with h0 | h0 <;> simp [h0]
      · push Not at h0
        have hmem := (hy h0.1).2
        have hdeep : ∀ j, y j ∈ deep (D (c j)) g.r := by
          have h1 := (hη_val c y hmem).1
          by_contra hnot; rw [ite_eq_right hnot] at h1; exact h0.2 h1
        have hint_eq : interaction (wrapPot g β γ ((ν : ℝ) * h)) (y + b_vec c) =
            interaction (wrapPot g β γ ((ν : ℝ) * h)) y := by
          unfold interaction
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          split_ifs
          · exact (wrapPot_shiftVec_eq g hγ hh hγL (hdeep i) (hdeep j)).2
          · rfl
        rw [hint_eq]; ring
    simp_rw [htr]
    have hint_c' (c : Fin k → (Fin d → Bool)) :
        Integrable (fun y => (η c y) ^ 2 * (interaction (wrapPot g β γ ((ν : ℝ) * h)) y * ‖ψ.val σ y‖ ^ 2)) :=
      (Tensor.integrable_of_bounded hv.measurable hv.bounded hψ σ).bdd_mul
        ((hη_mult c).smooth.continuous.pow 2).aestronglyMeasurable
        (.of_forall fun y => by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) ((hη_mult c).bound y))
    rw [← integral_finsetSum Finset.univ fun c _ => hint_c' c]
    refine integral_congr_ae ?_
    filter_upwards [hψ.2.1 σ] with y hy
    by_cases h0 : ψ.val σ y = 0
    · simp [h0]
    · have hmem := (hy h0).2
      rw [← Finset.sum_mul]
      have hsum1 : ∑ c : Fin k → (Fin d → Bool), (η c y) ^ 2 = 1 := by
        choose c₀ hc₀ using fun j => mem_iUnion.mp (hmem j)
        rw [Finset.sum_eq_single c₀]
        · rw [(hη_val c₀ y hmem).1, ite_eq_left hc₀]; simp
        · intro c _ hne
          have hnot : ¬ ∀ j, y j ∈ deep (D (c j)) g.r := fun hall => hne (funext fun j => by
            by_contra hneq; exact Set.disjoint_left.mp (hD_disj _ _ hneq)
              (deep_sub _ hr0 (hall j)) (deep_sub _ hr0 (hc₀ j)))
          rw [(hη_val c y hmem).1, ite_eq_right hnot]; simp
        · simp
      rw [hsum1, one_mul]
  have hcount_eq (ψ : Sector g k) (hψ : g.normalized (⋃ σ, deep (D σ) g.r) ψ) (b : Block d ν) :
      Tensor.observed (T ψ) (unitCell h (fun a => ⟨((b + s) a).val, ((b + s) a).val_lt⟩)) =
      Tensor.observed ψ (unitCell h (fun a => ⟨(b a).val, (b a).val_lt⟩)) := by
    unfold Tensor.observed Slice.meanPotential
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp_rw [hnorm_sq_split, Finset.mul_sum]
    have hbm1 : BM (Tensor.site (n := k) (unitCell h (fun a => ⟨((b + s) a).val, ((b + s) a).val_lt⟩))) :=
      BM.sum Finset.univ fun j _ => (unitCell_bm h _).comp (measurable_pi_apply j)
    have hbm2 : BM (Tensor.site (n := k) (unitCell h (fun a => ⟨(b a).val, (b a).val_lt⟩))) :=
      BM.sum Finset.univ fun j _ => (unitCell_bm h _).comp (measurable_pi_apply j)
    rw [integral_finsetSum Finset.univ fun c _ => Tensor.integrable_bm _ hbm1 σ]
    have htr (c : Fin k → (Fin d → Bool)) :
        ∫ y, Tensor.site (unitCell h (fun a => ⟨((b + s) a).val, ((b + s) a).val_lt⟩)) y *
          ‖((Truncate.mulSmooth ψ (hη_mult c)).shift (b_vec c)).val σ y‖ ^ 2 =
        ∫ y, (η c y) ^ 2 * (Tensor.site (unitCell h (fun a => ⟨(b a).val, (b a).val_lt⟩)) y * ‖ψ.val σ y‖ ^ 2) := by
      rw [← integral_add_right_eq_self (μ := volume)
        (fun y => Tensor.site (unitCell h (fun a => ⟨((b + s) a).val, ((b + s) a).val_lt⟩)) y *
          ‖((Truncate.mulSmooth ψ (hη_mult c)).shift (b_vec c)).val σ y‖ ^ 2) (b_vec c)]
      refine integral_congr_ae ?_
      filter_upwards [hψ.2.1 σ] with y hy
      simp only [Wave.shift, add_sub_cancel_right, Truncate.mulSmooth, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
      by_cases h0 : ψ.val σ y = 0 ∨ η c y = 0
      · rcases h0 with h0 | h0 <;> simp [h0]
      · push Not at h0
        have hmem := (hy h0.1).2
        have hdeep : ∀ j, y j ∈ deep (D (c j)) g.r := by
          have h1 := (hη_val c y hmem).1
          by_contra hnot; rw [ite_eq_right hnot] at h1; exact h0.2 h1
        have hsite_eq : Tensor.site (unitCell h (fun a => ⟨((b + s) a).val, ((b + s) a).val_lt⟩)) (y + b_vec c) =
            Tensor.site (unitCell h (fun a => ⟨(b a).val, (b a).val_lt⟩)) y := by
          unfold Tensor.site
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj_reg := deep_sub _ hr0 (hdeep j)
          obtain ⟨t, ht, hyj⟩ := mem_iUnion₂.mp hj_reg
          obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp ht
          have hsh := shift_box_mem hb' hyj
          have h1 : (y + b_vec c) j ∈ box h (torLift (b' + s)) := hsh
          have h2 : y j ∈ box h (torLift b') := hyj
          by_cases hbb' : b = b'
          · subst hbb'
            have he1 : index (fun a : Fin d => (⟨((b + s) a).val, ((b + s) a).val_lt⟩ : Fin ν)) = torLift (b + s) := rfl
            have he2 : index (fun a : Fin d => (⟨(b a).val, (b a).val_lt⟩ : Fin ν)) = torLift b := rfl
            rw [unitCell_one (by rwa [he1]), unitCell_one (by rwa [he2])]
          · have hne1 : (fun a : Fin d => (⟨((b + s) a).val, ((b + s) a).val_lt⟩ : Fin ν)) ≠
                (fun a : Fin d => (⟨((b' + s) a).val, ((b' + s) a).val_lt⟩ : Fin ν)) := fun h =>
              hbb' (add_right_cancel (funext fun a => ZMod.val_injective ν (congrArg Fin.val (congrFun h a))))
            have hne2 : (fun a : Fin d => (⟨(b a).val, (b a).val_lt⟩ : Fin ν)) ≠
                (fun a : Fin d => (⟨(b' a).val, (b' a).val_lt⟩ : Fin ν)) := fun h =>
              hbb' (funext fun a => ZMod.val_injective ν (congrArg Fin.val (congrFun h a)))
            have he1 : index (fun a : Fin d => (⟨((b' + s) a).val, ((b' + s) a).val_lt⟩ : Fin ν)) = torLift (b' + s) := rfl
            have he2 : index (fun a : Fin d => (⟨(b' a).val, (b' a).val_lt⟩ : Fin ν)) = torLift b' := rfl
            rw [unitCell_zero hh (by rwa [he1]) hne1, unitCell_zero hh (by rwa [he2]) hne2]
        rw [hsite_eq]; ring
    simp_rw [htr]
    have hint_c' (c : Fin k → (Fin d → Bool)) :
        Integrable (fun y => (η c y) ^ 2 * (Tensor.site (unitCell h (fun a => ⟨(b a).val, (b a).val_lt⟩)) y * ‖ψ.val σ y‖ ^ 2)) :=
      (Tensor.integrable_bm ψ hbm2 σ).bdd_mul ((hη_mult c).smooth.continuous.pow 2).aestronglyMeasurable
        (.of_forall fun y => by rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) ((hη_mult c).bound y))
    rw [← integral_finsetSum Finset.univ fun c _ => hint_c' c]
    refine integral_congr_ae ?_
    filter_upwards [hψ.2.1 σ] with y hy
    by_cases h0 : ψ.val σ y = 0
    · simp [h0]
    · have hmem := (hy h0).2
      rw [← Finset.sum_mul]
      have hsum1 : ∑ c : Fin k → (Fin d → Bool), (η c y) ^ 2 = 1 := by
        choose c₀ hc₀ using fun j => mem_iUnion.mp (hmem j)
        rw [Finset.sum_eq_single c₀]
        · rw [(hη_val c₀ y hmem).1, ite_eq_left hc₀]; simp
        · intro c _ hne
          have hnot : ¬ ∀ j, y j ∈ deep (D (c j)) g.r := fun hall => hne (funext fun j => by
            by_contra hneq; exact Set.disjoint_left.mp (hD_disj _ _ hneq)
              (deep_sub _ hr0 (hall j)) (deep_sub _ hr0 (hc₀ j)))
          rw [(hη_val c y hmem).1, ite_eq_right hnot]; simp
        · simp
      rw [hsum1, one_mul]
  exact ⟨T, hnorm, hoverlap, hkin_le, hpair_eq, hcount_eq⟩

/-- Push a `Canonical g E k` forward under piecewise torus shift `τ_s` from
`E = ⋃ σ, deep (region h (S_orth B s σ)) g.r` to
`E' = ⋃ σ, translated (deep (region h (S_orth B s σ)) g.r) (shiftVec ν h s σ)`. -/
lemma shiftTorus_canonical [NeZero ν] {g : Gas d} {β γ h x : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 < γ) (hh : 0 < h) (hγL : 1 ≤ γ * ((ν : ℝ) * h))
    (B : Finset (Block d ν)) (s : Block d ν) {k : ℕ}
    (w : Canonical g (⋃ σ : Fin d → Bool, deep (region h (S_orth B s σ)) g.r) k) :
    let E' := ⋃ σ : Fin d → Bool, translated (deep (region h (S_orth B s σ)) g.r) (shiftVec ν h s σ)
    ∃ w' : Canonical g E' k,
      w.payoff (wrapPot g β γ ((ν : ℝ) * h)) x ≤ w'.payoff (wrapPot g β γ ((ν : ℝ) * h)) x ∧
      ∀ b : Block d ν, amount w' h (fun a => ⟨((b + s) a).val, ((b + s) a).val_lt⟩) =
        amount w h (fun a => ⟨(b a).val, (b a).val_lt⟩) := by
  intro E'
  obtain ⟨T, hnorm, hoverlap, hkin_le, hpair_eq, hcount_eq⟩ :=
    exists_shiftTorus_map (g := g) hβ hγ hh hγL B s k
  let w' : Canonical g E' k :=
    { Index := w.Index
      finite := w.finite
      wave := fun i => T (w.wave i)
      p := w.p
      unit := fun i => hnorm (w.wave i) (w.unit i)
      orth := fun i j hne => (hoverlap _ _ (w.unit i) (w.unit j)).trans (w.orth i j hne)
      nonneg := w.nonneg
      trace := w.trace }
  refine ⟨w', ?_, fun b => ?_⟩
  · unfold Canonical.payoff Gas.energy
    refine Finset.sum_le_sum fun i _ => ?_
    have hk := hkin_le (w.wave i) (w.unit i)
    have hp := hpair_eq (w.wave i) (w.unit i)
    have hK := g.kinetic_pos.le
    have hpi := w.nonneg i
    have h1 := mul_le_mul_of_nonneg_left hk hK
    have h2 : x * (k : ℝ) - (g.K * (w.wave i).kinetic + (w.wave i).pair (wrapPot g β γ ((ν : ℝ) * h))) ≤
        x * (k : ℝ) - (g.K * (T (w.wave i)).kinetic + (T (w.wave i)).pair (wrapPot g β γ ((ν : ℝ) * h))) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hpi
    dsimp only [w']; linarith
  · unfold amount Canonical.count
    exact Finset.sum_congr rfl fun i _ => congrArg (w.p i * ·) (hcount_eq (w.wave i) (w.unit i) b)

/-! ## Step 7: Wrapped Kac `Attainable` product and `torMeasuredSystem_zero` -/

def cellToBlock [NeZero ν] (c : Cell d ν) : Block d ν := fun a => ((c a).val : ZMod ν)
def blockToCell [NeZero ν] (b : Block d ν) : Cell d ν := fun a => ⟨(b a).val, (b a).val_lt⟩

lemma blockToCell_left_inv [NeZero ν] (b : Block d ν) : cellToBlock (blockToCell b) = b := by
  funext a; simp [cellToBlock, blockToCell]

lemma blockToCell_right_inv [NeZero ν] (c : Cell d ν) : blockToCell (cellToBlock c) = c := by
  funext a; apply Fin.ext; simp [cellToBlock, blockToCell, ZMod.val_natCast_of_lt (c a).isLt]

def torBlockKernel [NeZero ν] (g : Gas d) (β γ h : ℝ) : Tensor.Kernel d (Cell d ν × Cell d ν) where
  left i := unitCell h i.1
  right i := unitCell h i.2
  coeff i := torLowKac g β γ h (cellToBlock i.2 - cellToBlock i.1)
  left_bm _ := unitCell_bm _ _
  right_bm _ := unitCell_bm _ _

lemma tor_block_force [NeZero ν] (g : Gas d) {β γ h : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hh : 1 ≤ h)
    (hν : 2 * (⌈1 / (γ * h)⌉₊ + 4) < ν)
    (x y : Pt d) (hxy : g.r ≤ eucl (x - y)) :
    wrapPot g β γ ((ν : ℝ) * h) (x - y) ≤ -(torBlockKernel (ν := ν) g β γ h).value x y := by
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  rw [wrapPot, g.short.range _ hxy, zero_sub, neg_le_neg_iff]
  by_cases hx : ∃ b : Cell d ν, x ∈ box h (index b)
  · obtain ⟨b, hb⟩ := hx
    by_cases hy : ∃ c : Cell d ν, y ∈ box h (index c)
    · obtain ⟨c, hc⟩ := hy
      have hval : (torBlockKernel (ν := ν) g β γ h).value x y =
          torLowKac g β γ h (cellToBlock c - cellToBlock b) := by
        unfold Tensor.Kernel.value
        rw [Finset.sum_eq_single (b, c)]
        · simp [torBlockKernel, unitCell_one hb, unitCell_one hc]
        · rintro ⟨b', c'⟩ _ hn
          by_cases hbb : b' = b
          · have hcc : c' ≠ c := fun h => hn (Prod.ext hbb h)
            simp [torBlockKernel, unitCell_zero hh0 hc hcc]
          · simp [torBlockKernel, unitCell_zero hh0 hb hbb]
        · simp
      rw [hval]
      have hbx : x ∈ box h (torLift (cellToBlock b)) := by
        convert hb using 2; funext a; simp [torLift, cellToBlock, index, ZMod.val_natCast_of_lt (b a).isLt]
      have hcy : y ∈ box h (torLift (cellToBlock c)) := by
        convert hc using 2; funext a; simp [torLift, cellToBlock, index, ZMod.val_natCast_of_lt (c a).isLt]
      exact (wrapJ_block_sandwich g hβ hγ hh0 hν hbx hcy).1
    · have hz (c : Cell d ν) : unitCell h c y = 0 := indicator_of_notMem (fun hc => hy ⟨c, hc⟩) _
      simp only [Tensor.Kernel.value, torBlockKernel, hz, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg (mul_nonneg hβ.le (pow_nonneg hγ.le d)) (wrapJ_nonneg g γ _ _)
  · have hz (b : Cell d ν) : unitCell h b x = 0 := indicator_of_notMem (fun hb => hx ⟨b, hb⟩) _
    simp only [Tensor.Kernel.value, torBlockKernel, hz, mul_zero, zero_mul, Finset.sum_const_zero]
    exact mul_nonneg (mul_nonneg hβ.le (pow_nonneg hγ.le d)) (wrapJ_nonneg g γ _ _)

def torBetween [NeZero ν] (g : Gas d) (β γ h : ℝ) (u v : Cell d ν → ℝ) : ℝ :=
  ∑ b : Cell d ν, ∑ c : Cell d ν, torLowKac g β γ h (cellToBlock c - cellToBlock b) * (u b * v c)

def torBonus [NeZero ν] {Z : Type*} [Fintype Z] [DecidableEq Z] (g : Gas d) (β γ h : ℝ)
    (u : Z → Cell d ν → ℝ) : ℝ :=
  ∑ i, ∑ j, if i ≠ j then torBetween g β γ h (u i) (u j) else 0

lemma tor_attainable_many [NeZero ν] {Z : Type*} [DecidableEq Z]
    {g : Gas d} {β γ h x : ℝ} {D : Z → Set (Pt d)} {p : Z → ℝ} {u : Z → Cell d ν → ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hh : 1 ≤ h) (hν : 2 * (⌈1 / (γ * h)⌉₊ + 4) < ν)
    (hD : ∀ i j, i ≠ j → Canonical.Apart (D i) (D j) g.r)
    (hw : ∀ i, Attainable g (wrapPot g β γ ((ν : ℝ) * h)) x h (D i) (p i) (u i)) (s : Finset Z) :
    Attainable g (wrapPot g β γ ((ν : ℝ) * h)) x h (⋃ i ∈ s, D i)
      ((∑ i ∈ s, p i) + (∑ i ∈ s, ∑ j ∈ s, if i ≠ j then torBetween g β γ h (u i) (u j) else 0) / 2)
      (∑ i ∈ s, u i) := by
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hv := wrapPot_short g hβ.le hγ (mul_pos (Nat.cast_pos.mpr (NeZero.pos ν)) hh0)
  let bPair (a b : Cell d ν → ℝ) : ℝ := (torBetween g β γ h a b + torBetween g β γ h b a) / 2
  let pr (v : Cell d ν → ℝ) (b : Cell d ν) : ℝ :=
    ∑ c : Cell d ν, (torLowKac g β γ h (cellToBlock c - cellToBlock b) +
      torLowKac g β γ h (cellToBlock b - cellToBlock c)) / 2 * v c
  have hrep (a b f : Cell d ν → ℝ) : test (f + pr b) a = test f a + bPair a b := by
    unfold test; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; congr 1
    unfold bPair torBetween pr
    rw [Finset.sum_comm (f := fun b' c' => torLowKac g β γ h (cellToBlock c' - cellToBlock b') * (b b' * a c'))]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => by ring
  have hprod {A B : Set (Pt d)} {pa pb : ℝ} {ua ub : Cell d ν → ℝ}
      (hAB : Canonical.Apart A B g.r)
      (ha : Attainable g (wrapPot g β γ ((ν : ℝ) * h)) x h A pa ua)
      (hb : Attainable g (wrapPot g β γ ((ν : ℝ) * h)) x h B pb ub) :
      Attainable g (wrapPot g β γ ((ν : ℝ) * h)) x h (A ∪ B) (pa + pb + bPair ua ub) (ua + ub) := by
    intro f Q H
    rw [test_add]
    suffices hp' : pa + test (f + pr ub) ua ≤ Q - pb - test f ub by rw [hrep] at hp'; linarith
    refine ha _ _ fun n w => ?_
    rw [hrep]
    let a : Cell d ν → ℝ := amount w h
    suffices hq' : pb + test (f + pr a) ub ≤ Q - w.payoff (wrapPot g β γ ((ν : ℝ) * h)) x - test f a by
      rw [hrep, show bPair ub a = bPair a ub by unfold bPair; rw [add_comm]] at hq'; unfold a at hq'; linarith
    refine hb _ _ fun m z => ?_
    rw [hrep, show bPair (amount z h) a = bPair a (amount z h) by unfold bPair; rw [add_comm]]
    let W := w.product z g.short.one_le hAB
    have ha_eq : (amount W h : Cell d ν → ℝ) = a + amount z h := funext fun c =>
      Canonical.product_count _ _ _ _ (unitCell_bm h c)
    have hH := H _ W
    rw [ha_eq, test_add] at hH
    have he := Canonical.symmetric_gain (torBlockKernel (ν := ν) g β γ h) w z g.short.one_le hAB hv x
      (fun y₁ hy₁ y₂ hy₂ => tor_block_force g hβ hγ hh hν _ _ (hAB y₁ hy₁ y₂ hy₂))
      (fun y₂ hy₂ y₁ hy₁ => tor_block_force g hβ hγ hh hν _ _ (by rw [eucl_sub_comm]; exact hAB y₁ hy₁ y₂ hy₂))
    have hge (w₁ : Canonical g A n) (w₂ : Canonical g B m) :
        Canonical.gain (torBlockKernel (ν := ν) g β γ h) w₁ w₂ = torBetween (ν := ν) g β γ h (amount w₁ h) (amount w₂ h) := by
      rw [Canonical.gain, Fintype.sum_prod_type]; rfl
    have hge' (w₁ : Canonical g B m) (w₂ : Canonical g A n) :
        Canonical.gain (torBlockKernel (ν := ν) g β γ h) w₁ w₂ = torBetween (ν := ν) g β γ h (amount w₁ h) (amount w₂ h) := by
      rw [Canonical.gain, Fintype.sum_prod_type]; rfl
    rw [hge, hge'] at he
    change w.payoff _ x + z.payoff _ x + bPair a (amount z h) ≤ W.payoff _ x at he
    linarith
  induction s using Finset.induction_on with
  | empty => simpa using attainable_zero (d := d) (t := ν) g (wrapPot g β γ ((ν : ℝ) * h)) x h ∅
  | insert z s hz ih =>
    have hd : Canonical.Apart (D z) (⋃ i ∈ s, D i) g.r := fun y₁ hy₁ y₂ hy₂ => by
      obtain ⟨i, hi, hy₂'⟩ := mem_iUnion₂.mp hy₂
      exact hD z i (fun h : z = i => hz (h ▸ hi)) y₁ hy₁ y₂ hy₂'
    have hs : (⋃ i ∈ insert z s, D i) = D z ∪ ⋃ i ∈ s, D i := by simp
    have hcr : (∑ i ∈ insert z s, ∑ j ∈ insert z s, if i ≠ j then torBetween g β γ h (u i) (u j) else 0) / 2 =
        (∑ i ∈ s, ∑ j ∈ s, if i ≠ j then torBetween g β γ h (u i) (u j) else 0) / 2 + bPair (u z) (∑ i ∈ s, u i) := by
      simp only [Finset.sum_insert hz, ne_eq, not_true_eq_false, ite_false, zero_add, Finset.sum_add_distrib]
      have h1 : ∑ i ∈ s, (if ¬z = i then torBetween g β γ h (u z) (u i) else 0) =
          torBetween g β γ h (u z) (∑ i ∈ s, u i) := by
        refine (Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (fun h : z = i => hz (h ▸ hi))]).trans ?_
        unfold torBetween; simp only [Finset.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
      have h2 : ∑ i ∈ s, (if ¬i = z then torBetween g β γ h (u i) (u z) else 0) =
          torBetween g β γ h (∑ i ∈ s, u i) (u z) := by
        refine (Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (fun h : i = z => hz (h ▸ hi))]).trans ?_
        unfold torBetween; simp only [Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
      rw [h1, h2]; unfold bPair; ring
    rw [hs, hcr, Finset.sum_insert hz, Finset.sum_insert hz, ← add_assoc, add_assoc (p z)]
    exact hprod hd (hw z) ih

lemma tor_bonus_loss [NeZero ν] {Z : Type*} [Fintype Z] [DecidableEq Z]
    {g : Gas d} {β γ h : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hh : 1 ≤ h) (h1 : γ * h ≤ 1)
    {u v : Z → Cell d ν → ℝ} (hv0 : ∀ z i, 0 ≤ v z i) (hle : ∀ z i, v z i ≤ u z i)
    (hcap : ∀ i, ∑ z, u z i ≤ cellCount d h) :
    torBonus g β γ h u / 2 ≤ torBonus g β γ h v / 2 +
      β * ((d : ℝ) + 3) ^ d * ∑ z, ∑ i, (u z i - v z i) := by
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hhd_pos : 0 < h ^ d := pow_pos hh0 d
  have hrow_sum (b : Block d ν) : ∑ c : Block d ν, torLowKac g β γ h (c - b) ≤ β / h ^ d := by
    have hre : ∑ c : Block d ν, torLowKac g β γ h (c - b) = ∑ k : Block d ν, torLowKac g β γ h k :=
      Finset.sum_equiv (Equiv.subRight b) (fun _ => by simp) (fun _ _ => rfl)
    rw [hre, le_div_iff₀' hhd_pos, Finset.mul_sum]; exact torLowKac_sum_le g hβ hγ hh0 h1
  have hcol_sum (c : Block d ν) : ∑ b : Block d ν, torLowKac g β γ h (c - b) ≤ β / h ^ d := by
    have hre : ∑ b : Block d ν, torLowKac g β γ h (c - b) = ∑ k : Block d ν, torLowKac g β γ h k :=
      Finset.sum_equiv (Equiv.subLeft c) (fun _ => by simp) (fun _ _ => rfl)
    rw [hre, le_div_iff₀' hhd_pos, Finset.mul_sum]; exact torLowKac_sum_le g hβ hγ hh0 h1
  have hcc_le : cellCount d h / h ^ d ≤ ((d : ℝ) + 3) ^ d := by
    rw [div_le_iff₀ hhd_pos]; unfold cellCount; rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have hbet_row (a b : Cell d ν → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, b i ≤ cellCount d h) :
      torBetween g β γ h a b ≤ β * ((d : ℝ) + 3) ^ d * ∑ i, a i := by
    unfold torBetween; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ∑ j : Cell d ν, torLowKac g β γ h (cellToBlock j - cellToBlock i) * (a i * b j)
        ≤ ∑ j : Cell d ν, torLowKac g β γ h (cellToBlock j - cellToBlock i) * (a i * cellCount d h) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb j) (ha i))
            (torLowKac_nonneg g hβ hγ hh0 _)
      _ = (∑ j : Cell d ν, torLowKac g β γ h (cellToBlock j - cellToBlock i)) * (cellCount d h * a i) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (β / h ^ d) * (cellCount d h * a i) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (cellCount_nonneg hh0.le) (ha i))
          have hbij : ∑ j : Cell d ν, torLowKac g β γ h (cellToBlock j - cellToBlock i) =
              ∑ c : Block d ν, torLowKac g β γ h (c - cellToBlock i) :=
            Finset.sum_equiv ⟨cellToBlock, blockToCell, blockToCell_right_inv, blockToCell_left_inv⟩
              (fun _ => by simp) (fun _ _ => rfl)
          rw [hbij]; exact hrow_sum _
      _ = β * (cellCount d h / h ^ d) * a i := by ring
      _ ≤ β * ((d : ℝ) + 3) ^ d * a i := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcc_le hβ.le) (ha i)
  have hbet_col (a b : Cell d ν → ℝ) (ha : ∀ i, a i ≤ cellCount d h) (hb : ∀ i, 0 ≤ b i) :
      torBetween g β γ h a b ≤ β * ((d : ℝ) + 3) ^ d * ∑ i, b i := by
    unfold torBetween; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc ∑ i : Cell d ν, torLowKac g β γ h (cellToBlock j - cellToBlock i) * (a i * b j)
        ≤ ∑ i : Cell d ν, torLowKac g β γ h (cellToBlock j - cellToBlock i) * (cellCount d h * b j) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ha i) (hb j))
            (torLowKac_nonneg g hβ hγ hh0 _)
      _ = (∑ i : Cell d ν, torLowKac g β γ h (cellToBlock j - cellToBlock i)) * (cellCount d h * b j) := by
          rw [← Finset.sum_mul]
      _ ≤ (β / h ^ d) * (cellCount d h * b j) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (cellCount_nonneg hh0.le) (hb j))
          have hbij : ∑ i : Cell d ν, torLowKac g β γ h (cellToBlock j - cellToBlock i) =
              ∑ c : Block d ν, torLowKac g β γ h (cellToBlock j - c) :=
            Finset.sum_equiv ⟨cellToBlock, blockToCell, blockToCell_right_inv, blockToCell_left_inv⟩
              (fun _ => by simp) (fun _ _ => rfl)
          rw [hbij]; exact hcol_sum _
      _ = β * (cellCount d h / h ^ d) * b j := by ring
      _ ≤ β * ((d : ℝ) + 3) ^ d * b j := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcc_le hβ.le) (hb j)
  let r : Z → Cell d ν → ℝ := fun z => u z - v z
  have hr0 (z : Z) (i : Cell d ν) : 0 ≤ r z i := sub_nonneg.mpr (hle z i)
  have hu0 (z : Z) (i : Cell d ν) : 0 ≤ u z i := (hv0 z i).trans (hle z i)
  have hdiff : torBonus g β γ h u - torBonus g β γ h v ≤
      torBetween g β γ h (∑ z, r z) (∑ z, u z) + torBetween g β γ h (∑ z, v z) (∑ z, r z) := by
    have hpt (i j : Z) : torBetween g β γ h (u i) (u j) - torBetween g β γ h (v i) (v j) =
        torBetween g β γ h (r i) (u j) + torBetween g β γ h (v i) (r j) := by
      unfold torBetween; simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, r, Pi.sub_apply]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    have hnn (i j : Z) : 0 ≤ torBetween g β γ h (r i) (u j) + torBetween g β γ h (v i) (r j) :=
      add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (torLowKac_nonneg g hβ hγ hh0 _) (mul_nonneg (hr0 _ _) (hu0 _ _)))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (torLowKac_nonneg g hβ hγ hh0 _) (mul_nonneg (hv0 _ _) (hr0 _ _)))
    have hle_all : torBonus g β γ h u - torBonus g β γ h v ≤
        ∑ i, ∑ j, (torBetween g β γ h (r i) (u j) + torBetween g β γ h (v i) (r j)) := by
      unfold torBonus; simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · exact (hpt i j).le
      · rw [sub_self]; exact hnn i j
    have hboth (a b : Z → Cell d ν → ℝ) :
        ∑ i, ∑ j, torBetween g β γ h (a i) (b j) = torBetween g β γ h (∑ i, a i) (∑ j, b j) := by
      have hr (i : Z) : ∑ j, torBetween g β γ h (a i) (b j) = torBetween g β γ h (a i) (∑ j, b j) := by
        unfold torBetween; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [Finset.sum_comm]; simp only [Finset.sum_apply, Finset.mul_sum]
      simp_rw [hr]
      unfold torBetween; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c₂ _ => ?_
      simp only [Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
    refine hle_all.trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, hboth]
  have h1' := hbet_row (∑ z, r z) (∑ z, u z) (fun i => by simp only [Finset.sum_apply]; exact Finset.sum_nonneg fun z _ => hr0 z i)
    (fun i => by simp only [Finset.sum_apply]; exact hcap i)
  have h2' := hbet_col (∑ z, v z) (∑ z, r z)
    (fun i => by simp only [Finset.sum_apply]; exact (Finset.sum_le_sum fun z _ => hle z i).trans (hcap i))
    (fun i => by simp only [Finset.sum_apply]; exact Finset.sum_nonneg fun z _ => hr0 z i)
  have hsum_r : ∑ i, (∑ z, r z) i = ∑ z, ∑ i, (u z i - v z i) := by
    simp only [Finset.sum_apply, r, Pi.sub_apply]; exact Finset.sum_comm
  rw [hsum_r] at h1' h2'
  linarith

/-! ## Step 8: Main zero-temperature theorem `torMeasuredSystem_zero` -/

lemma attainable_convex [NeZero ν] {ι : Type*} [Fintype ι] {g : Gas d} {V : Pt d → ℝ} {μ h : ℝ}
    {A : Set (Pt d)} {q : ι → ℝ} {p : ι → ℝ} {u : ι → Cell d ν → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (ha : ∀ i, 0 < q i → Attainable g V μ h A (p i) (u i)) :
    Attainable g V μ h A (∑ i, q i * p i) (fun c => ∑ i, q i * u i c) := by
  intro f Q H
  have hi (i : ι) : q i * p i + q i * test f (u i) ≤ q i * Q := by
    rcases (hq0 i).eq_or_lt with hz | hp
    · simp [← hz]
    · have := ha i hp f Q H
      have := mul_le_mul_of_nonneg_left this hp.le
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hq1, one_mul] at hsum
  have htest : test f (fun c => ∑ i, q i * u i c) = ∑ i, q i * test f (u i) := by
    unfold test; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [htest]; exact hsum

set_option maxHeartbeats 1200000 in
/-- Unconditional construction of `TorMeasuredSystem` with `S = 0` at zero temperature (`g.T = 0`). -/
theorem torMeasuredSystem_zero (g : Gas d) (hT : g.T = 0) {M_bnd : ℝ} (hM : 0 < M_bnd) :
    ∃ C_cor > 0,
      ∀ (β x : ℝ), 0 < β → β ≤ M_bnd → |x| ≤ M_bnd →
      ∀ (γ h : ℝ), 0 < γ → g.r + 5 ≤ h → γ * h ≤ 1 →
      ∀ (ν : ℕ) [NeZero ν], 2 * (⌈1 / (γ * h)⌉₊ + 4) < ν → ∀ (n : ℕ) (u : Canonical g (cube d ((ν : ℝ) * h)) n)
        (Z : Type) [Fintype Z] [DecidableEq Z]
        (Q : Z → Position d n → ℝ) (D : ℝ) (hD : 0 ≤ D) (hQ : ∀ z, Outcome (Q z) D),
        (∀ y, ∑ z, Q z y = 1) →
        (∀ z (π : Equiv.Perm (Fin n)) y, Q z (y ∘ π) = Q z y) →
        Nonempty (TorMeasuredSystem g β γ h x D u Q hD hQ C_cor) := by
  classical
  obtain ⟨B_p, hB⟩ := profile_bound
  have hr0 : 0 ≤ g.r := zero_le_one.trans g.short.one_le
  have hBφ_nn : 0 ≤ siteBound d g.short.finiteRange.choose g.r := siteBound_nonneg d _ g.r
  have hBJ_nn : 0 ≤ g.long.bounded.choose := (g.long.nonneg 0).trans (g.long.bounded.choose_spec 0)
  let C_single : ℝ := (siteBound d g.short.finiteRange.choose g.r + g.K * slopeCost d B_p + 1) * cellPrice d g.r
  let C_row : ℝ := siteBound d g.short.finiteRange.choose g.r +
    M_bnd * (3 : ℝ) ^ d * g.long.bounded.choose * (2 * (d : ℝ) + 4) ^ d
  let C_step : ℝ := (M_bnd + C_row + g.K * slopeCost d B_p + M_bnd * ((d : ℝ) + 3) ^ d) * cellPrice d g.r
  let C_cor : ℝ := max (C_single + 1) ((4 * (d : ℝ) + 1) * C_step + 1)
  have hCcor_pos : 0 < C_cor := lt_of_lt_of_le (by unfold C_single cellPrice facePrice slopeCost; have := g.kinetic_pos; positivity) (le_max_left _ _)
  refine ⟨C_cor, hCcor_pos, ?_⟩
  intro β x hβ hβM hxM γ h hγ hh hγh1 ν _ hν n u Z _ _ Q D hD hQ hQsum hQsym
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := zero_lt_one.trans_le hh1
  have hγ1 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le hh1).trans hγh1
  have hγL : 1 ≤ γ * ((ν : ℝ) * h) := by
    have h1 : 1 / (γ * h) ≤ (ν : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈1 / (γ * h)⌉₊ ≤ ν by omega))
    have h2 := (div_le_iff₀ (mul_pos hγ hh0)).mp h1
    linarith
  have hv_short := wrapPot_short g hβ.le hγ (mul_pos (Nat.cast_pos.mpr (NeZero.pos ν)) hh0)
  have hrow_wrap : RowBound (wrapPot g β γ ((ν : ℝ) * h)) C_row := by
    intro N y hy i s hi
    refine (wrapPot_rowBound g hβ.le hγ hγ1 N y hy i s hi).trans ?_
    unfold C_row
    have : 0 ≤ (3 : ℝ) ^ d * g.long.bounded.choose * (2 * (d : ℝ) + 4) ^ d := by positivity
    nlinarith
  have hCrow_nn : 0 ≤ C_row := by unfold C_row; positivity
  refine ⟨{
    S := fun _ _ => 0
    ent_empty := fun _ => rfl
    ent_nonneg := fun _ _ => le_rfl
    ent_ssa := fun _ _ _ => by simp
    ent_measure := by simp [hT]
    single_block := fun z hz b c_floor Lc hLc hcf_pay hcf_lip => by
      simp only [hT, mul_zero, zero_sub]
      have hs := single_block_zero hT hh u Q hD hQ hQsym hB z hz b c_floor Lc hLc hcf_pay hcf_lip
      have hC_le : C_single ≤ C_cor := le_trans (by linarith) (le_max_left _ _)
      have hmul := mul_le_mul_of_nonneg_right hC_le (show 0 ≤ (1 + Lc) * h ^ (d - 1) by positivity)
      linarith
    glue_pieces := fun m idx sh B hidx_pos hB_disj => ?_
  }⟩
  simp only [hT, mul_zero, add_zero]
  -- For each j : Fin m, build unionMask on B j and push forward Attainable through shiftTorus_canonical!
  let D_orth (j : Fin m) (σ : Fin d → Bool) : Set (Pt d) := region h (S_orth (B j) (sh j) σ)
  have hD_meas (j : Fin m) (σ : Fin d → Bool) : MeasurableSet (D_orth j σ) := measurable_region h _
  have hD_disj (j : Fin m) {σ₁ σ₂ : Fin d → Bool} (hne : σ₁ ≠ σ₂) : Disjoint (D_orth j σ₁) (D_orth j σ₂) :=
    region_disjoint hh0 (S_orth_disjoint (B j) (sh j) hne)
  let m_orth (j : Fin m) (σ : Fin d → Bool) : ℝ :=
    ((boundaryCells (S_orth (B j) (sh j) σ)).card : ℝ) * (cellPrice d g.r * h ^ (d - 1))
  have hstrip (j : Fin m) (σ : Fin d → Bool) : StripBound (D_orth j σ) g.r (m_orth j σ) :=
    strip_packing hr0 hh (board_ne g.dim hh0 (S_orth_sub_board (B j) (sh j) σ))
  let wM (j : Fin m) : Mask d := unionMask hB (D_orth j) hr0 (fun _ _ h => hD_disj j h)
  have hfits (j : Fin m) :
      (wM j).Fits (⋃ σ, D_orth j σ) (⋃ σ, deep (D_orth j σ) g.r)
        (∑ σ, m_orth j σ) ((∑ σ, m_orth j σ) * slopeCost d B_p) :=
    unionMask_fits hB (D_orth j) (m_orth j) hr0 (hD_meas j) (fun _ _ h => hD_disj j h) (hstrip j)
  have hD_union_eq (j : Fin m) : (⋃ σ : Fin d → Bool, D_orth j σ) = region h ((B j).image torLift) := by
    ext y; simp only [D_orth, S_orth, region, mem_iUnion, Finset.mem_image]
    constructor
    · rintro ⟨σ, t, ⟨b, hb, rfl⟩, hy⟩
      exact ⟨torLift b, ⟨b, (Finset.mem_filter.mp hb).1, rfl⟩, hy⟩
    · rintro ⟨t, ⟨b, hb, rfl⟩, hy⟩
      have hmem : b ∈ (Finset.univ : Finset (Fin d → Bool)).biUnion (orthB (B j) (sh j)) := by
        rw [orthB_biUnion]; exact hb
      obtain ⟨σ, _, hbσ⟩ := Finset.mem_biUnion.mp hmem
      exact ⟨σ, torLift b, ⟨b, hbσ, rfl⟩, hy⟩
  let E' (j : Fin m) : Set (Pt d) :=
    ⋃ σ : Fin d → Bool, translated (deep (D_orth j σ) g.r) (shiftVec ν h (sh j) σ)
  -- Each E' j ⊆ deep (region h (((B j).image (· + sh j)).image torLift)) g.r ⊆ cube d (ν * h)!
  have hE'_sub_deep (j : Fin m) :
      E' j ⊆ deep (region h (((B j).image (· + sh j)).image torLift)) g.r := by
    intro z hz
    obtain ⟨σ, hzσ⟩ := mem_iUnion.mp hz
    change z - shiftVec ν h (sh j) σ ∈ deep (D_orth j σ) g.r at hzσ
    have hreg_sub : translated (D_orth j σ) (shiftVec ν h (sh j) σ) ⊆
        region h (((B j).image (· + sh j)).image torLift) := by
      intro y hy
      obtain ⟨t, ht, hyb⟩ := mem_iUnion₂.mp hy
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
      refine mem_iUnion₂.mpr ⟨torLift (b + sh j),
        Finset.mem_image.mpr ⟨b + sh j, Finset.mem_image.mpr ⟨b, (Finset.mem_filter.mp hb).1, rfl⟩, rfl⟩, ?_⟩
      simpa [sub_add_cancel] using shift_box_mem hb hyb
    change g.r < infDist z (region h (((B j).image (· + sh j)).image torLift))ᶜ
    have hne_c : (region h (((B j).image (· + sh j)).image torLift))ᶜ.Nonempty :=
      board_ne g.dim hh0 fun t ht => by
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_image.mpr ⟨blockToCell c, Finset.mem_univ _, rfl⟩
    have hinf_le : infDist (z - shiftVec ν h (sh j) σ) (D_orth j σ)ᶜ ≤
        infDist z (region h (((B j).image (· + sh j)).image torLift))ᶜ :=
      (Metric.le_infDist hne_c).mpr fun y hy => by
        have hy' : y - shiftVec ν h (sh j) σ ∈ (D_orth j σ)ᶜ := fun hin => hy (hreg_sub hin)
        calc infDist (z - shiftVec ν h (sh j) σ) (D_orth j σ)ᶜ
            ≤ dist (z - shiftVec ν h (sh j) σ) (y - shiftVec ν h (sh j) σ) := infDist_le_dist_of_mem hy'
          _ = dist z y := by simp [dist_eq_norm_sub]
    exact lt_of_lt_of_le hzσ hinf_le
  have hE'_cube (j : Fin m) : E' j ⊆ cube d ((ν : ℝ) * h) :=
    (hE'_sub_deep j).trans (board_inside hr0 hh0 fun t ht => by
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_image.mpr ⟨blockToCell c, Finset.mem_univ _, rfl⟩)
  have hE'_apart (j₁ j₂ : Fin m) (hne : j₁ ≠ j₂) : Canonical.Apart (E' j₁) (E' j₂) g.r := by
    have hdisj_img : Disjoint (((B j₁).image (· + sh j₁)).image torLift)
        (((B j₂).image (· + sh j₂)).image torLift) := by
      refine Finset.disjoint_left.mpr fun t h1 h2 => ?_
      obtain ⟨c₁, hc1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨c₂, hc2, heq⟩ := Finset.mem_image.mp h2
      have hce : c₁ = c₂ := funext fun a => by
        have ha := congrFun heq a; simp only [torLift, Nat.cast_inj] at ha; exact (ZMod.val_injective ν) ha.symm
      exact Finset.disjoint_left.mp (hB_disj j₁ j₂ hne) hc1 (hce ▸ hc2)
    intro y₁ hy1 y₂ hy2
    exact deep_apart hr0 (region_disjoint hh0 hdisj_img) y₁ (hE'_sub_deep j₁ hy1) y₂ (hE'_sub_deep j₂ hy2)
  -- Per-piece weights q j i, payoffs P_att j, shifted occupations V_att j and U_sharp j!
  let ψ_ji (j : Fin m) (i : u.Index) : Sector g n := Truncate.mulSmooth (u.wave i) ((hQ (idx j)).multiplier hD)
  let q (j : Fin m) (i : u.Index) : ℝ := (measProb u Q (idx j))⁻¹ * (u.p i * (ψ_ji j i).mass)
  have hq0 (j : Fin m) (i : u.Index) : 0 ≤ q j i :=
    mul_nonneg (inv_nonneg.mpr (hidx_pos j).le) (mul_nonneg (u.nonneg i) (Localization.mass_nonneg _))
  have hq1 (j : Fin m) : ∑ i, q j i = 1 := by
    unfold q; rw [← Finset.mul_sum]
    have hm_eq : ∑ i, u.p i * (ψ_ji j i).mass = measProb u Q (idx j) := by
      unfold measProb Slice.meanPotential Wave.mass ψ_ji
      refine Finset.sum_congr rfl fun i _ => congrArg (u.p i * ·) (Finset.sum_congr rfl fun σ _ =>
        integral_congr_ae (.of_forall fun y => by
          simp only [Truncate.mulSmooth, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            mul_pow, Real.sq_sqrt ((hQ (idx j)).nonneg y)]))
    rw [hm_eq, inv_mul_cancel₀ (hidx_pos j).ne']
  let φ_ji (j : Fin m) (i : u.Index) : Sector g n := Localization.normalize (ψ_ji j i)
  let P_att (j : Fin m) : ℝ := ∑ i, q j i * (wM j).payoff g (wrapPot g β γ ((ν : ℝ) * h)) x (φ_ji j i)
  let V_att (j : Fin m) (c : Cell d ν) : ℝ :=
    ∑ i, q j i * (wM j).amount (φ_ji j i) h (blockToCell (cellToBlock c - sh j))
  let U_sharp (j : Fin m) (c : Cell d ν) : ℝ :=
    if cellToBlock c - sh j ∈ B j then measNum u Q (idx j) (cellToBlock c - sh j) else 0
  -- 1. Each (P_att j, V_att j) is Attainable on E' j!
  have hatt_j (j : Fin m) :
      Attainable g (wrapPot g β γ ((ν : ℝ) * h)) x h (E' j) (P_att j) (V_att j) := by
    refine attainable_convex (hq0 j) (hq1 j) fun i hqi => ?_
    have hmp : 0 < (ψ_ji j i).mass := by
      by_contra! hle
      have h0 : (ψ_ji j i).mass = 0 := le_antisymm hle (Localization.mass_nonneg _)
      have : q j i = 0 := by unfold q; rw [h0, mul_zero, mul_zero]
      linarith
    have hnorm_ji := normalized_mulSmooth_symm (u.unit i) hD (hQ (idx j)) (hQsym (idx j)) hmp
    have hatt_raw := Mask.attainable (hfits j) hnorm_ji hv_short x h ν
    -- Push hatt_raw from ⋃ σ, deep (D_orth j σ) g.r to E' j via shiftTorus_canonical!
    intro f Q_bnd H_bnd
    have htest_out : test (fun c => f (blockToCell (cellToBlock c + sh j))) ((wM j).amount (φ_ji j i) h) =
        test f (fun c => (wM j).amount (φ_ji j i) h (blockToCell (cellToBlock c - sh j))) := by
      unfold test
      let e_cell : Cell d ν ≃ Cell d ν :=
        { toFun := fun c => blockToCell (cellToBlock c + sh j)
          invFun := fun c => blockToCell (cellToBlock c - sh j)
          left_inv := fun c => by simp [blockToCell_left_inv, blockToCell_right_inv]
          right_inv := fun c => by simp [blockToCell_left_inv, blockToCell_right_inv] }
      exact Finset.sum_equiv e_cell (fun _ => by simp) fun c _ => by
        simp [e_cell, blockToCell_left_inv, blockToCell_right_inv]
    rw [← htest_out]
    refine hatt_raw (fun c => f (blockToCell (cellToBlock c + sh j))) Q_bnd fun k w_k => ?_
    obtain ⟨w_k', hpay_le, hcnt_eq⟩ := shiftTorus_canonical hβ.le hγ hh0 hγL (B j) (sh j) w_k
    have htest_eq : test (fun c => f (blockToCell (cellToBlock c + sh j))) (amount w_k h) =
        test f (amount w_k' h) := by
      unfold test
      let e_cell : Cell d ν ≃ Cell d ν :=
        { toFun := fun c => blockToCell (cellToBlock c + sh j)
          invFun := fun c => blockToCell (cellToBlock c - sh j)
          left_inv := fun c => by simp [blockToCell_left_inv, blockToCell_right_inv]
          right_inv := fun c => by simp [blockToCell_left_inv, blockToCell_right_inv] }
      refine Finset.sum_equiv e_cell (fun _ => by simp) fun c _ => ?_
      have h1 := hcnt_eq (cellToBlock c)
      simp only [e_cell, Equiv.coe_fn_mk]
      change f (blockToCell (cellToBlock c + sh j)) * amount w_k h c =
        f (blockToCell (cellToBlock c + sh j)) * amount w_k' h (blockToCell (cellToBlock c + sh j))
      have hc_eq : (fun a : Fin d => (⟨(cellToBlock c a).val, (cellToBlock c a).val_lt⟩ : Fin ν)) = c :=
        blockToCell_right_inv c
      rw [hc_eq] at h1
      rw [← h1]
      rfl
    have hH := H_bnd k w_k'
    linarith [htest_eq, hpay_le, hH]
  -- 2. Combine all j : Fin m using tor_attainable_many!
  have hBdd_wrap : BddAbove (payoffs g (wrapPot g β γ ((ν : ℝ) * h)) x ((ν : ℝ) * h)) :=
    wrap_bddAbove g hβ hγ (ground_pressure_limit g hT β hγ) x ((ν : ℝ) * h)
      (mul_pos (Nat.cast_pos.mpr (NeZero.pos ν)) hh0)
  have hdom : (∑ j : Fin m, P_att j) + torBonus g β γ h V_att / 2 ≤ wrapTot g β γ x ((ν : ℝ) * h) := by
    have hmany := tor_attainable_many hβ hγ hh1 hν hE'_apart hatt_j Finset.univ (x := x)
    have h0 := hmany 0 (wrapTot g β γ x ((ν : ℝ) * h)) fun k w_k => by
      simp only [test, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      exact (w_k.mono (iUnion₂_subset fun j _ => hE'_cube j)).payoff_le hBdd_wrap
    simpa [test, torBonus] using h0
  -- 3. Compare ∑ j, sharp_j ≤ ∑ j, P_att j + (|x| + C_row + g.K * slopeCost) * ∑ j, ∑ σ, m_orth j σ!
  have hsharp_le (j : Fin m) :
      x * (∑ b ∈ B j, measNum u Q (idx j) b) - (∑ b ∈ B j, measKin u hD hQ (idx j) b) -
        (∑ b ∈ B j, ∑ c ∈ B j, measPair (β := β) (γ := γ) u Q (idx j) b c) / 2 ≤
      P_att j + (|x| + C_row + g.K * slopeCost d B_p) * ∑ σ, m_orth j σ := by
    -- Express LHS as ∑ i, q j i * sharp g wrapPot x (φ_ji j i) (region h ((B j).image torLift))!
    have hlhs_eq :
        x * (∑ b ∈ B j, measNum u Q (idx j) b) - (∑ b ∈ B j, measKin u hD hQ (idx j) b) -
          (∑ b ∈ B j, ∑ c ∈ B j, measPair (β := β) (γ := γ) u Q (idx j) b c) / 2 =
        ∑ i, q j i * sharp g (wrapPot g β γ ((ν : ℝ) * h)) x (φ_ji j i) (region h ((B j).image torLift)) := by
      have hi_eq (i : u.Index) :
          q j i * sharp g (wrapPot g β γ ((ν : ℝ) * h)) x (φ_ji j i) (region h ((B j).image torLift)) =
          (measProb u Q (idx j))⁻¹ * (u.p i * (
            x * (∑ b ∈ B j, Slice.meanPotential (ψ_ji j i) (number h (torLift b))) -
            (∑ b ∈ B j, blockKin g h (ψ_ji j i) b) +
            (1 / 2) * (∑ b ∈ B j, ∑ c ∈ B j, Slice.meanPotential (ψ_ji j i) (links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift c))))) := by
        rcases (Localization.mass_nonneg (ψ_ji j i)).eq_or_lt with hm0 | hmp
        · have hval0 (σ) : ∀ᵐ y, (ψ_ji j i).val σ y = 0 := Localization.val_ae_zero hm0.symm σ
          have hgrad0 (σ) (k_i) (a) : ∀ᵐ y, (ψ_ji j i).grad σ k_i a y = 0 := Localization.grad_ae_zero (ψ_ji j i) (hval0 σ) k_i a
          have hbk0 (b : Block d ν) : blockKin g h (ψ_ji j i) b = 0 := by
            unfold blockKin; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ =>
              Finset.sum_eq_zero fun k_i _ => Finset.sum_eq_zero fun a _ =>
                setIntegral_eq_zero_of_ae_eq_zero (by filter_upwards [hgrad0 σ k_i a] with y hy _; simp [hy]))
          have hmp0 (f : Position d n → ℝ) : Slice.meanPotential (ψ_ji j i) f = 0 := by
            unfold Slice.meanPotential; refine Finset.sum_eq_zero fun σ _ => integral_eq_zero_of_ae
              (by filter_upwards [hval0 σ] with y hy; simp [hy])
          simp [q, ← hm0, hbk0, hmp0]
        · have hnorm_ji := normalized_mulSmooth_symm (u.unit i) hD (hQ (idx j)) (hQsym (idx j)) hmp
          have hcore : Core (φ_ji j i) := fun σ => (hnorm_ji.2.1 σ).mono fun _ hy hne => (hy hne).1
          rw [sharp_eq_block_sum hv_short hh0 (φ_ji j i) hcore (B j)]
          have hscale_kin (b : Block d ν) : blockKin g h (ψ_ji j i) b = (ψ_ji j i).mass * blockKin g h (φ_ji j i) b := by
            unfold blockKin φ_ji Localization.normalize Truncate.scale Truncate.mulSmooth; rw [mul_left_comm]; congr 1
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k_i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [← integral_const_mul]; refine setIntegral_congr_ae ((measurable_box h (torLift b)).preimage (measurable_pi_apply k_i)) (.of_forall fun y _ => ?_)
            dsimp only
            have hfc : fderiv ℝ (fun _ : Position d n => (Real.sqrt (ψ_ji j i).mass)⁻¹) y (dir k_i a) = 0 := by
              rw [fderiv_const_apply]; rfl
            rw [hfc, Complex.ofReal_zero, zero_mul, add_zero]
            simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
              mul_pow, inv_pow, Real.sq_sqrt hmp.le]; field_simp [hmp.ne']
          have hscale_mp (f : Position d n → ℝ) : Slice.meanPotential (ψ_ji j i) f = (ψ_ji j i).mass * Slice.meanPotential (φ_ji j i) f := by
            unfold Slice.meanPotential φ_ji Localization.normalize Truncate.scale Truncate.mulSmooth
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
            rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun y => ?_)
            simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
              mul_pow, inv_pow, Real.sq_sqrt hmp.le]; field_simp [hmp.ne']
          simp_rw [hscale_kin, hscale_mp, ← Finset.mul_sum]
          unfold q; ring
      simp_rw [hi_eq]
      have hnorm_Q (i : u.Index) (σ) (y : Position d n) (f : Position d n → ℝ) :
          (Q (idx j) y * f y) * ‖(u.wave i).val σ y‖ ^ 2 = f y * ‖(ψ_ji j i).val σ y‖ ^ 2 := by
        simp only [ψ_ji, Truncate.mulSmooth, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ((hQ (idx j)).nonneg y)]; ring
      have hT1 : x * (∑ b ∈ B j, measNum u Q (idx j) b) =
          ∑ i, (measProb u Q (idx j))⁻¹ * (u.p i * (x * ∑ b ∈ B j, Slice.meanPotential (ψ_ji j i) (number h (torLift b)))) := by
        unfold measNum measMean Slice.meanPotential
        simp_rw [hnorm_Q]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun σ _ => by ring
      have hT2 : ∑ b ∈ B j, measKin u hD hQ (idx j) b =
          ∑ i, (measProb u Q (idx j))⁻¹ * (u.p i * ∑ b ∈ B j, blockKin g h (ψ_ji j i) b) := by
        unfold measKin
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
      have hT3' : -(∑ b ∈ B j, ∑ c ∈ B j, measPair (β := β) (γ := γ) u Q (idx j) b c) / 2 =
          ∑ i, (measProb u Q (idx j))⁻¹ * (u.p i * ((1 / 2) * ∑ b ∈ B j, ∑ c ∈ B j,
            Slice.meanPotential (ψ_ji j i) (links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift c)))) := by
        unfold measPair measMean Slice.meanPotential
        simp_rw [hnorm_Q]
        simp only [Finset.sum_neg_distrib, neg_neg, Finset.mul_sum]
        rw [Finset.sum_div]
        simp_rw [Finset.sum_div]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun σ _ => by ring
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [← hT1, ← hT2, ← hT3']; ring
    rw [hlhs_eq]
    have hi_le (i : u.Index) :
        q j i * sharp g (wrapPot g β γ ((ν : ℝ) * h)) x (φ_ji j i) (region h ((B j).image torLift)) ≤
        q j i * ((wM j).payoff g (wrapPot g β γ ((ν : ℝ) * h)) x (φ_ji j i) +
          (|x| + C_row + g.K * slopeCost d B_p) * ∑ σ, m_orth j σ) := by
      rcases (hq0 j i).eq_or_lt with hz | hqp
      · simp [← hz]
      · refine mul_le_mul_of_nonneg_left ?_ hqp.le
        have hmp : 0 < (ψ_ji j i).mass := by
          by_contra! hle; have h0 : (ψ_ji j i).mass = 0 := le_antisymm hle (Localization.mass_nonneg _)
          have : q j i = 0 := by unfold q; rw [h0, mul_zero, mul_zero]
          linarith
        have hnorm_ji := normalized_mulSmooth_symm (u.unit i) hD (hQ (idx j)) (hQsym (idx j)) hmp
        have he := Mask.energy (hfits j) hv_short hnorm_ji hCrow_nn hrow_wrap x
        rw [hD_union_eq j] at he
        linarith
    calc _ ≤ ∑ i, q j i * ((wM j).payoff g (wrapPot g β γ ((ν : ℝ) * h)) x (φ_ji j i) +
            (|x| + C_row + g.K * slopeCost d B_p) * ∑ σ, m_orth j σ) := Finset.sum_le_sum fun i _ => hi_le i
      _ = P_att j + (|x| + C_row + g.K * slopeCost d B_p) * ∑ σ, m_orth j σ := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hq1 j, one_mul]; rfl
  -- 4. Compare torBonus U_sharp / 2 ≤ torBonus V_att / 2 + β * (d + 3)^d * ∑ j, ∑ σ, m_orth j σ!
  have hV_nn (j : Fin m) (c : Cell d ν) : 0 ≤ V_att j c :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hq0 j i) (Mask.nonneg_amount (wM j) (φ_ji j i) h _)
  have hsharp_cnt_eq (j : Fin m) (c : Cell d ν) :
      U_sharp j c = ∑ i, q j i * sharpCount (φ_ji j i) (region h ((B j).image torLift)) h (blockToCell (cellToBlock c - sh j)) := by
    let b := cellToBlock c - sh j
    by_cases hb : b ∈ B j
    · simp only [U_sharp, b, hb, ite_true]
      have hterm (i : u.Index) :
          q j i * sharpCount (φ_ji j i) (region h ((B j).image torLift)) h (blockToCell b) =
          (measProb u Q (idx j))⁻¹ * (u.p i * Slice.meanPotential (ψ_ji j i) (number h (torLift b))) := by
        rcases (Localization.mass_nonneg (ψ_ji j i)).eq_or_lt with hm0 | hmp
        · have hval0 (σ) : ∀ᵐ y, (ψ_ji j i).val σ y = 0 := Localization.val_ae_zero hm0.symm σ
          have hmp0 (f : Position d n → ℝ) : Slice.meanPotential (ψ_ji j i) f = 0 :=
            Finset.sum_eq_zero fun σ _ => integral_eq_zero_of_ae (by filter_upwards [hval0 σ] with y hy; simp [hy])
          simp [q, ← hm0, hmp0]
        · have hsc_eq : sharpCount (φ_ji j i) (region h ((B j).image torLift)) h (blockToCell b) =
              Slice.meanPotential (φ_ji j i) (number h (torLift b)) := by
            unfold sharpCount Slice.meanPotential
            refine Finset.sum_congr rfl fun σ _ => integral_congr_ae (.of_forall fun y => congrArg (· * _) ?_)
            unfold localCount unitCell number
            have hfilt : (selected (region h ((B j).image torLift)) y).filter (fun k => y k ∈ box h (index (blockToCell b))) =
                occupants h (torLift b) y := by
              ext k; simp only [Finset.mem_filter, mem_selected, occupants]
              have hidx : index (blockToCell b) = torLift b := rfl
              rw [hidx]; exact ⟨fun h => h.2, fun h => ⟨mem_iUnion₂.mpr ⟨torLift b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, h⟩, h⟩⟩
            simp only [indicator_apply, ← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hsc_eq]
          have hscale : Slice.meanPotential (ψ_ji j i) (number h (torLift b)) =
              (ψ_ji j i).mass * Slice.meanPotential (φ_ji j i) (number h (torLift b)) := by
            unfold Slice.meanPotential φ_ji Localization.normalize Truncate.scale Truncate.mulSmooth
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
            rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun y => ?_)
            simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
              mul_pow, inv_pow, Real.sq_sqrt hmp.le]; field_simp [hmp.ne']
          rw [hscale]; unfold q; ring
      change measNum u Q (idx j) b = ∑ i, q j i * sharpCount (φ_ji j i) (region h ((B j).image torLift)) h (blockToCell b)
      simp_rw [hterm, ← Finset.mul_sum]
      unfold measNum measMean Slice.meanPotential; congr 1
      refine Finset.sum_congr rfl fun i _ => congrArg (u.p i * ·) (Finset.sum_congr rfl fun σ _ =>
        integral_congr_ae (.of_forall fun y => by
          change (Q (idx j) y * number h (torLift b) y) * ‖(u.wave i).val σ y‖ ^ 2 =
            number h (torLift b) y * ‖(ψ_ji j i).val σ y‖ ^ 2
          simp only [ψ_ji, Truncate.mulSmooth, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            mul_pow, Real.sq_sqrt ((hQ (idx j)).nonneg y)]; ring))
    · simp only [U_sharp, b, hb, ite_false]
      symm; refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
      refine sharp_absent h (blockToCell b) ?_ (φ_ji j i)
      refine region_box_disjoint hh0 fun hmem => hb ?_
      obtain ⟨b', hb', heq⟩ := Finset.mem_image.mp hmem
      have hbb : b' = b := funext fun a => by
        have ha := congrFun heq a; simp only [torLift, index, blockToCell, Nat.cast_inj] at ha
        exact (ZMod.val_injective ν) ha
      exact hbb ▸ hb'
  have hV_le_U (j : Fin m) (c : Cell d ν) : V_att j c ≤ U_sharp j c := by
    rw [hsharp_cnt_eq j c]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases (hq0 j i).eq_or_lt with hz | hqp
    · simp [← hz]
    · refine mul_le_mul_of_nonneg_left ?_ hqp.le
      have hmp : 0 < (ψ_ji j i).mass := by
        by_contra! hle; have h0 : (ψ_ji j i).mass = 0 := le_antisymm hle (Localization.mass_nonneg _)
        have : q j i = 0 := by unfold q; rw [h0, mul_zero, mul_zero]
        linarith
      have hnorm_ji := normalized_mulSmooth_symm (u.unit i) hD (hQ (idx j)) (hQsym (idx j)) hmp
      have hle := Mask.amount_le (hfits j) hnorm_ji h (blockToCell (cellToBlock c - sh j))
      rwa [hD_union_eq j] at hle
  have hU_cap (c : Cell d ν) : ∑ j : Fin m, U_sharp j c ≤ cellCount d h := by
    by_cases hex : ∃ j₀ : Fin m, cellToBlock c - sh j₀ ∈ B j₀
    · obtain ⟨j₀, hj₀⟩ := hex
      have hother (j : Fin m) (hne : j ≠ j₀) : cellToBlock c - sh j ∉ B j := fun hj =>
        Finset.disjoint_left.mp (hB_disj j j₀ hne)
          (Finset.mem_image.mpr ⟨cellToBlock c - sh j, hj, sub_add_cancel _ _⟩)
          (Finset.mem_image.mpr ⟨cellToBlock c - sh j₀, hj₀, sub_add_cancel _ _⟩)
      rw [Finset.sum_eq_single j₀ (fun j _ hne => by simp [U_sharp, hother j hne]) (by simp),
        hsharp_cnt_eq j₀ c]
      calc ∑ i, q j₀ i * sharpCount (φ_ji j₀ i) (region h ((B j₀).image torLift)) h (blockToCell (cellToBlock c - sh j₀))
          ≤ ∑ i, q j₀ i * cellCount d h := Finset.sum_le_sum fun i _ => by
            rcases (hq0 j₀ i).eq_or_lt with hz | hqp
            · simp [← hz]
            · refine mul_le_mul_of_nonneg_left ?_ hqp.le
              have hmp : 0 < (ψ_ji j₀ i).mass := by
                by_contra! hle; have h0 : (ψ_ji j₀ i).mass = 0 := le_antisymm hle (Localization.mass_nonneg _)
                have : q j₀ i = 0 := by unfold q; rw [h0, mul_zero, mul_zero]
                linarith
              exact sharp_cap (normalized_mulSmooth_symm (u.unit i) hD (hQ (idx j₀)) (hQsym (idx j₀)) hmp)
                (measurable_region h _) hh0 _
        _ = cellCount d h := by rw [← Finset.sum_mul, hq1 j₀, one_mul]
    · push Not at hex; simp [U_sharp, hex, cellCount_nonneg hh0.le]
  have hloss_j (j : Fin m) : ∑ c : Cell d ν, (U_sharp j c - V_att j c) ≤ ∑ σ, m_orth j σ := by
    simp_rw [hsharp_cnt_eq j, V_att, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [Finset.sum_comm]
    calc ∑ i, ∑ c : Cell d ν, q j i *
            (sharpCount (φ_ji j i) (region h ((B j).image torLift)) h (blockToCell (cellToBlock c - sh j)) -
              (wM j).amount (φ_ji j i) h (blockToCell (cellToBlock c - sh j)))
        ≤ ∑ i, q j i * (∑ σ, m_orth j σ) := Finset.sum_le_sum fun i _ => by
          rw [← Finset.mul_sum]
          rcases (hq0 j i).eq_or_lt with hz | hqp
          · simp [← hz]
          · refine mul_le_mul_of_nonneg_left ?_ hqp.le
            have hmp : 0 < (ψ_ji j i).mass := by
              by_contra! hle; have h0 : (ψ_ji j i).mass = 0 := le_antisymm hle (Localization.mass_nonneg _)
              have : q j i = 0 := by unfold q; rw [h0, mul_zero, mul_zero]
              linarith
            have hnorm_ji := normalized_mulSmooth_symm (u.unit i) hD (hQ (idx j)) (hQsym (idx j)) hmp
            let e_cell : Cell d ν ≃ Cell d ν :=
              { toFun := fun c => blockToCell (cellToBlock c - sh j)
                invFun := fun c => blockToCell (cellToBlock c + sh j)
                left_inv := fun c => by simp [blockToCell_left_inv, blockToCell_right_inv]
                right_inv := fun c => by simp [blockToCell_left_inv, blockToCell_right_inv] }
            have hreidx : ∑ c : Cell d ν,
                (sharpCount (φ_ji j i) (region h ((B j).image torLift)) h (blockToCell (cellToBlock c - sh j)) -
                  (wM j).amount (φ_ji j i) h (blockToCell (cellToBlock c - sh j))) =
                ∑ c : Cell d ν,
                  (sharpCount (φ_ji j i) (region h ((B j).image torLift)) h c - (wM j).amount (φ_ji j i) h c) :=
              Finset.sum_equiv e_cell (fun _ => by simp) (fun _ _ => rfl)
            rw [hreidx]
            have ht := Mask.total_loss (hfits j) hnorm_ji hh0 ν
            rwa [hD_union_eq j] at ht
      _ = ∑ σ, m_orth j σ := by rw [← Finset.sum_mul, hq1 j, one_mul]
  have hbon_eq :
      ∑ j₁ : Fin m, ∑ j₂ : Fin m, (if j₁ ≠ j₂ then
        ∑ b ∈ B j₁, ∑ c ∈ B j₂,
          torLowKac g β γ h ((b + sh j₁) - (c + sh j₂)) * measNum u Q (idx j₁) b * measNum u Q (idx j₂) c
        else 0) = torBonus g β γ h U_sharp := by
    rw [Finset.sum_comm]
    unfold torBonus
    refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun j₁ _ => ?_
    by_cases hne : j₂ ≠ j₁
    · rw [ite_eq_left hne.symm, ite_eq_left hne]
      unfold torBetween U_sharp
      let e₁ : Block d ν ≃ Cell d ν :=
        { toFun := fun b => blockToCell (b + sh j₁)
          invFun := fun c => cellToBlock c - sh j₁
          left_inv := fun b => by simp [blockToCell_left_inv]
          right_inv := fun c => by simp [blockToCell_right_inv] }
      let e₂ : Block d ν ≃ Cell d ν :=
        { toFun := fun b => blockToCell (b + sh j₂)
          invFun := fun c => cellToBlock c - sh j₂
          left_inv := fun b => by simp [blockToCell_left_inv]
          right_inv := fun c => by simp [blockToCell_right_inv] }
      have hrhs : ∑ c₂ : Cell d ν, ∑ c₁ : Cell d ν,
            torLowKac g β γ h (cellToBlock c₁ - cellToBlock c₂) *
              ((if cellToBlock c₂ - sh j₂ ∈ B j₂ then measNum u Q (idx j₂) (cellToBlock c₂ - sh j₂) else 0) *
               (if cellToBlock c₁ - sh j₁ ∈ B j₁ then measNum u Q (idx j₁) (cellToBlock c₁ - sh j₁) else 0)) =
          ∑ c ∈ B j₂, ∑ b ∈ B j₁,
            torLowKac g β γ h ((b + sh j₁) - (c + sh j₂)) * (measNum u Q (idx j₂) c * measNum u Q (idx j₁) b) := by
        have hstep1 : ∑ c₂ : Cell d ν, ∑ c₁ : Cell d ν,
            torLowKac g β γ h (cellToBlock c₁ - cellToBlock c₂) *
              ((if cellToBlock c₂ - sh j₂ ∈ B j₂ then measNum u Q (idx j₂) (cellToBlock c₂ - sh j₂) else 0) *
               (if cellToBlock c₁ - sh j₁ ∈ B j₁ then measNum u Q (idx j₁) (cellToBlock c₁ - sh j₁) else 0)) =
            ∑ c : Block d ν, ∑ b : Block d ν,
              torLowKac g β γ h ((b + sh j₁) - (c + sh j₂)) *
                ((if c ∈ B j₂ then measNum u Q (idx j₂) c else 0) *
                 (if b ∈ B j₁ then measNum u Q (idx j₁) b else 0)) := by
          refine Finset.sum_equiv e₂.symm (fun _ => by simp) fun c₂ _ => ?_
          refine Finset.sum_equiv e₁.symm (fun _ => by simp) fun c₁ _ => ?_
          simp only [e₁, e₂, Equiv.coe_fn_symm_mk, sub_add_cancel]
        rw [hstep1]
        symm
        calc ∑ c ∈ B j₂, ∑ b ∈ B j₁,
              torLowKac g β γ h ((b + sh j₁) - (c + sh j₂)) * (measNum u Q (idx j₂) c * measNum u Q (idx j₁) b)
            = ∑ c ∈ B j₂, ∑ b : Block d ν,
              torLowKac g β γ h ((b + sh j₁) - (c + sh j₂)) *
                ((if c ∈ B j₂ then measNum u Q (idx j₂) c else 0) *
                 (if b ∈ B j₁ then measNum u Q (idx j₁) b else 0)) := by
              refine Finset.sum_congr rfl fun c hc => ?_
              calc ∑ b ∈ B j₁, torLowKac g β γ h ((b + sh j₁) - (c + sh j₂)) * (measNum u Q (idx j₂) c * measNum u Q (idx j₁) b)
                  = ∑ b ∈ B j₁, torLowKac g β γ h ((b + sh j₁) - (c + sh j₂)) *
                      ((if c ∈ B j₂ then measNum u Q (idx j₂) c else 0) *
                       (if b ∈ B j₁ then measNum u Q (idx j₁) b else 0)) :=
                    Finset.sum_congr rfl fun b hb => by rw [ite_eq_left hc, ite_eq_left hb]
                _ = ∑ b : Block d ν, torLowKac g β γ h ((b + sh j₁) - (c + sh j₂)) *
                      ((if c ∈ B j₂ then measNum u Q (idx j₂) c else 0) *
                       (if b ∈ B j₁ then measNum u Q (idx j₁) b else 0)) :=
                    Finset.sum_subset (Finset.subset_univ (B j₁)) fun b _ hb => by rw [ite_eq_right hb, mul_zero, mul_zero]
          _ = ∑ c : Block d ν, ∑ b : Block d ν,
              torLowKac g β γ h ((b + sh j₁) - (c + sh j₂)) *
                ((if c ∈ B j₂ then measNum u Q (idx j₂) c else 0) *
                 (if b ∈ B j₁ then measNum u Q (idx j₁) b else 0)) :=
              Finset.sum_subset (Finset.subset_univ (B j₂)) fun c _ hc => Finset.sum_eq_zero fun b _ => by rw [ite_eq_right hc, zero_mul, mul_zero]
      rw [hrhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    · rw [ite_eq_right (fun h => hne h.symm), ite_eq_right hne]
  have hbon_loss := tor_bonus_loss (g := g) hβ hγ hh1 hγh1 hV_nn hV_le_U hU_cap
  have horth := orthant_boundary_le (by have := g.dim; omega) sh B hB_disj
  have hsum_m : ∑ j : Fin m, ∑ σ : Fin d → Bool, m_orth j σ ≤
      (cellPrice d g.r * h ^ (d - 1)) * (4 * (d : ℝ) * (ν : ℝ) ^ (d - 1) + (1 + 2 * (d : ℝ)) * ∑ j : Fin m, ((torBoundary (B j)).card : ℝ)) := by
    unfold m_orth; simp_rw [← Finset.sum_mul]
    rw [mul_comm (cellPrice d g.r * h ^ (d - 1))]
    exact mul_le_mul_of_nonneg_right horth (by unfold cellPrice facePrice; positivity)
  have htot_err : (|x| + C_row + g.K * slopeCost d B_p + β * ((d : ℝ) + 3) ^ d) * ∑ j : Fin m, ∑ σ, m_orth j σ ≤
      C_cor * h ^ (d - 1) * (((ν : ℝ) ^ (d - 1)) + ∑ j : Fin m, ((torBoundary (B j)).card : ℝ)) := by
    have hcoeff : |x| + C_row + g.K * slopeCost d B_p + β * ((d : ℝ) + 3) ^ d ≤
        M_bnd + C_row + g.K * slopeCost d B_p + M_bnd * ((d : ℝ) + 3) ^ d := by
      have : 0 ≤ ((d : ℝ) + 3) ^ d := by positivity
      nlinarith
    have hstep1 := mul_le_mul hcoeff hsum_m
      (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun σ _ => by unfold m_orth cellPrice facePrice; positivity)
      (by unfold slopeCost; have := g.kinetic_pos; positivity)
    have h4d : 4 * (d : ℝ) * (ν : ℝ) ^ (d - 1) + (1 + 2 * (d : ℝ)) * ∑ j : Fin m, ((torBoundary (B j)).card : ℝ) ≤
        (4 * (d : ℝ) + 1) * ((ν : ℝ) ^ (d - 1) + ∑ j : Fin m, ((torBoundary (B j)).card : ℝ)) := by
      have h1 : 0 ≤ (ν : ℝ) ^ (d - 1) := by positivity
      have h2 : 0 ≤ ∑ j : Fin m, ((torBoundary (B j)).card : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith
    have hC_ge : (4 * (d : ℝ) + 1) * C_step ≤ C_cor := le_trans (by linarith) (le_max_right _ _)
    have hCstep_nn : 0 ≤ C_step := by unfold C_step cellPrice facePrice slopeCost; have := g.kinetic_pos; positivity
    calc _ ≤ C_step * h ^ (d - 1) * (4 * (d : ℝ) * (ν : ℝ) ^ (d - 1) + (1 + 2 * (d : ℝ)) * ∑ j : Fin m, ((torBoundary (B j)).card : ℝ)) := by
          refine hstep1.trans_eq ?_; unfold C_step; ring
      _ ≤ C_step * h ^ (d - 1) * ((4 * (d : ℝ) + 1) * ((ν : ℝ) ^ (d - 1) + ∑ j : Fin m, ((torBoundary (B j)).card : ℝ))) :=
          mul_le_mul_of_nonneg_left h4d (by positivity)
      _ = ((4 * (d : ℝ) + 1) * C_step) * h ^ (d - 1) * ((ν : ℝ) ^ (d - 1) + ∑ j : Fin m, ((torBoundary (B j)).card : ℝ)) := by ring
      _ ≤ C_cor * h ^ (d - 1) * ((ν : ℝ) ^ (d - 1) + ∑ j : Fin m, ((torBoundary (B j)).card : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (by positivity))
            (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
  have hsum_sh := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hsharp_le j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_sh
  have hsum_loss := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hloss_j j
  have hbon_mul := mul_le_mul_of_nonneg_left hsum_loss (show 0 ≤ β * ((d : ℝ) + 3) ^ d by positivity)
  rw [hbon_eq]
  linarith [hsum_sh, hdom, hbon_loss, hbon_mul, htot_err]

end QuantumVDW.TwoPhase




