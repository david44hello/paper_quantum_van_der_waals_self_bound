module

public import QuantumVDW.Inputs.FockSSA
public import QuantumVDW.Inputs.Published
public import QuantumVDW.TorusMeasureState
public import QuantumVDW.TorusZeroSystem
public import QuantumVDW.BlockEntropy
public import QuantumVDW.CanonicalNear

/-!
# Positive-Temperature `TorMeasuredSystem` (`0 < g.T`)
## version 0.10 — 20261227.

Proves the full `TorMeasuredSystem` package for positive temperature (`0 < g.T`)
from ONLY the Section 2.1 Fock-space primitives in `Published.FockSSA` (`eq:SSA`
and `eq:SvsT`) and `Published.ThermalLimit`:
1. **Proposition 4.2(a)** (`ent_measure`): proved unconditionally via Gram-matrix
   diagonalization in `TorusMeasureState.lean`.
2. **Lemma 2.1 (Corridors)**: proved by combining `CorridorReduction.subadd`,
   `CorridorReduction.cube_svsT`, `Corridor.Mask.total_grad`, `Corridor.Mask.pointwise_net`,
   and unit-cube strip coverings.
3. **Lemma 2.2(a)** (`single_block`): proved from Lemma 2.1, `Modes.Block.bound`,
   sector-count entropy `g.T * log(scale * h^d) ≤ C * h^(d-1)`, and Lipschitz removal.
4. **Proposition 5.2 corridor gluing** (`glue_pieces`, with explicit
   `2 * (⌈1 / (γ * h)⌉₊ + 4) < ν` guard): proved from Lemma 2.1, finite grand-canonical
   tensor products (`Grand.product` with exact entropy additivity), piecewise torus
   shifts (`exists_shiftTorus_map`), `tor_bonus_loss`, and `orthant_boundary_le`.
-/

@[expose] public section
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ComplexConjugate
noncomputable section

namespace QuantumVDW.TwoPhase
open Torus Glue Corridor Kac GridCut Packing Truncate Slice Fock _root_.QuantumVDW.Localization

variable {d ν n : ℕ}

/-! ## Step 1: Lemma 2.1 kinetic+potential corridor identity keeping `Fock.corrKin` -/

lemma gradPart_split_corridor {g : Gas d} {D E : Set (Pt d)} {m k : ℝ} {w : Mask d}
    (hf : w.Fits D E m k) (ψ : Sector g n) (σ : Fin (g.spin ^ n))
    (a : Fin n → Bool) (x : Position d n) :
    gradPart (w.piece ψ a) σ (fiber a true) x +
      gradPart (w.piece ψ a) σ (selected D x \ fiber a true) x =
      gradPart (w.piece ψ a) σ (selected D x) x := by
  classical
  have h1 : gradPart (w.piece ψ a) σ (fiber a true) x =
      gradPart (w.piece ψ a) σ (selected D x ∩ fiber a true) x := by
    unfold gradPart
    symm; refine Finset.sum_subset Finset.inter_subset_right fun i hi hn => ?_
    have hx : x i ∉ D := fun h => hn (Finset.mem_inter.mpr ⟨mem_selected.mpr h, hi⟩)
    exact Finset.sum_eq_zero fun j _ => by simp [Mask.outside_grad hf ψ σ a x hi hx j]
  rw [h1]
  unfold gradPart
  have hdisj_is : Disjoint (selected D x ∩ fiber a true) (selected D x \ fiber a true) :=
    Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hunion_is : (selected D x ∩ fiber a true) ∪ (selected D x \ fiber a true) = selected D x := by
    ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  rw [← Finset.sum_union hdisj_is, hunion_is]

lemma kinetic_with_corr {g : Gas d} {D E : Set (Pt d)} {m k : ℝ} {w : Mask d}
    (hf : w.Fits D E m k) (ψ : Sector g n) (σ : Fin (g.spin ^ n))
    (x : Position d n) (hx : ψ.val σ x ≠ 0 → separated x) :
    (∑ a : Fin n → Bool, gradPart (w.piece ψ a) σ (fiber a true) x) +
      (∑ a : Fin n → Bool, gradPart (w.piece ψ a) σ (selected D x \ fiber a true) x) ≤
      gradPart ψ σ (selected D x) x + k * ‖ψ.val σ x‖ ^ 2 := by
  rw [← Finset.sum_add_distrib]
  simp_rw [gradPart_split_corridor hf ψ σ]
  unfold gradPart
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Bool)))
    (t := (Finset.univ : Finset (Fin d))), Mask.total_grad]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
  refine add_le_add le_rfl ?_
  by_cases h0 : ψ.val σ x = 0
  · simp [h0]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (hf.price n x (hx h0))) (sq_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma corridor_energy_with_kin {g : Gas d} {D E : Set (Pt d)} {m k L C μ R : ℝ}
    {v : Pt d → ℝ} {w : Mask d}
    (hf : w.Fits D E m k) (hv : IsShortForce v R) (u : Canonical g (cube d L) n)
    (hc : 0 ≤ C) (hb : RowBound v C) :
    (∑ i, u.p i * sharp g v μ (u.wave i) D) + corrKin g D w u ≤
      (∑ i, u.p i * w.payoff g v μ (u.wave i)) + (|μ| + C) * m + g.K * k := by
  have hwave (ψ : Sector g n) (hψ : g.normalized (cube d L) ψ) :
      sharp g v μ ψ D + g.K * ∑ a : Fin n → Bool, ∑ σ,
        ∫ y, gradPart (w.piece ψ a) σ (selected D y \ fiber a true) y ≤
      w.payoff g v μ ψ + (|μ| + C) * m + g.K * k := by
    let Err : ℝ := (|μ| + C) * m + g.K * k
    have hcore : Core ψ := fun σ => (hψ.2.1 σ).mono fun _ hx hn => (hx hn).1
    have hF_int (a : Fin n → Bool) (σ : Fin (g.spin ^ n)) :
        Integrable (fun x => localNet g v μ (w.piece ψ a) σ (fiber a true) x) :=
      localNet_int hv (w.groups hψ a).1 μ σ (fiber a true)
    have hG_int (a : Fin n → Bool) (σ : Fin (g.spin ^ n)) :
        Integrable (fun x => gradPart (w.piece ψ a) σ (selected D x \ fiber a true) x) := by
      refine integrate_selection (f := fun s x => gradPart (w.piece ψ a) σ (s \ fiber a true) x) hf.outer fun s => ?_
      unfold gradPart
      exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun b _ =>
        ((w.piece ψ a).gradSquare σ j b).norm.integrable_sq
    have hσ (σ : Fin (g.spin ^ n)) :
        (∫ x, localNet g v μ ψ σ (selected D x) x) +
          g.K * ∑ a : Fin n → Bool, ∫ x, gradPart (w.piece ψ a) σ (selected D x \ fiber a true) x ≤
        (∑ a : Fin n → Bool, ∫ x, localNet g v μ (w.piece ψ a) σ (fiber a true) x) +
          Err * ∫ x, ‖ψ.val σ x‖ ^ 2 := by
      have hL1 := integrate_selection hf.outer (localNet_int hv hcore μ σ)
      have hL2 := (integrable_finsetSum Finset.univ fun a _ => hG_int a σ).const_mul g.K
      have hR1 := integrable_finsetSum Finset.univ fun a _ => hF_int a σ
      have hR2 := (Packing.integrable_norm_sq ψ σ).const_mul Err
      rw [← integral_finsetSum _ fun a _ => hG_int a σ, ← integral_const_mul, ← integral_add hL1 hL2,
        ← integral_finsetSum _ fun a _ => hF_int a σ, ← integral_const_mul, ← integral_add hR1 hR2]
      refine integral_mono_ae (hL1.add hL2) (hR1.add hR2) ?_
      filter_upwards [hcore σ] with x hx
      have hn := Mask.pointwise_net hf hv hc hb μ ψ σ x hx
      have hg := mul_le_mul_of_nonneg_left (kinetic_with_corr hf ψ σ x hx) g.kinetic_pos.le
      simp only [localNet, Finset.sum_sub_distrib, ← Finset.mul_sum, Err]
      linarith
    have ht := Finset.sum_le_sum (s := Finset.univ) fun σ _ => hσ σ
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
      Finset.sum_add_distrib, ← Finset.mul_sum, show (∑ σ, ∫ x, ‖ψ.val σ x‖ ^ 2) = 1 from hψ.1,
      mul_one, Finset.sum_comm (f := fun σ a => ∫ x, localNet g v μ (w.piece ψ a) σ (fiber a true) x)] at ht
    have he (a : Fin n → Bool) :
        (∑ σ, ∫ x, localNet g v μ (w.piece ψ a) σ (fiber a true) x) =
        Kac.share g v μ (w.piece ψ a) (left (frame (fiber a true))) :=
      localNet_total hv (w.groups hψ a).1 μ _
    simp_rw [he] at ht
    unfold Err at ht
    change sharp g v μ ψ D + _ ≤ w.payoff g v μ ψ + _ at ht
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hwave (u.wave i) (u.unit i)) (u.nonneg i)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, u.trace, one_mul] at hsum
  unfold corrKin
  rw [Finset.mul_sum]
  have hre : ∑ i, u.p i * (g.K * ∑ a, ∑ σ, ∫ y, gradPart (w.piece (u.wave i) a) σ (selected D y \ fiber a true) y) =
      ∑ i, g.K * (u.p i * ∑ a, ∑ σ, ∫ y, gradPart (w.piece (u.wave i) a) σ (selected D y \ fiber a true) y) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hre] at hsum
  linarith

/-! ## Step 1b: Kinetic additivity and multi-cube `eq:SvsT` from single-cube `cube_svsT` -/

lemma sum_corrCubeKin_le_corrKin {g : Gas d} {L δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {D : Set (Pt d)} (hD : MeasurableSet D) (w : Mask d)
    (u : Canonical g (cube d L) n) (cov : Finset (Site d))
    (hsub : ∀ c ∈ cov, box δ₀ c ⊆ D) :
    ∑ c ∈ cov, corrCubeKin g δ₀ w u c ≤ corrKin g D w u := by
  classical
  have hwave (ψ : Sector g n) (a : Fin n → Bool) (σ : Fin (g.spin ^ n)) :
      ∑ c ∈ cov, ∫ y, gradPart (w.piece ψ a) σ (selected (box δ₀ c) y \ fiber a true) y ≤
      ∫ y, gradPart (w.piece ψ a) σ (selected D y \ fiber a true) y := by
    have hint_c (c : Site d) :
        Integrable (fun y => gradPart (w.piece ψ a) σ (selected (box δ₀ c) y \ fiber a true) y) :=
      integrate_selection (f := fun s y => gradPart (w.piece ψ a) σ (s \ fiber a true) y)
        (measurable_box δ₀ c) fun s =>
          integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
            ((w.piece ψ a).gradSquare σ j k).norm.integrable_sq
    have hint_D :
        Integrable (fun y => gradPart (w.piece ψ a) σ (selected D y \ fiber a true) y) :=
      integrate_selection (f := fun s y => gradPart (w.piece ψ a) σ (s \ fiber a true) y)
        hD fun s =>
          integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
            ((w.piece ψ a).gradSquare σ j k).norm.integrable_sq
    rw [← integral_finsetSum cov fun c _ => hint_c c]
    refine integral_mono (integrable_finsetSum cov fun c _ => hint_c c) hint_D fun y => ?_
    unfold gradPart
    have hdisj : (cov : Set (Site d)).PairwiseDisjoint fun c => selected (box δ₀ c) y \ fiber a true := by
      intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun j hj1 hj2 => hne ?_
      have h1 : y j ∈ box δ₀ c₁ := mem_selected.mp (Finset.mem_sdiff.mp hj1).1
      have h2 : y j ∈ box δ₀ c₂ := mem_selected.mp (Finset.mem_sdiff.mp hj2).1
      exact ((mem_box hδ₀).mp h1).symm.trans ((mem_box hδ₀).mp h2)
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    intro j hj
    obtain ⟨c, hc, hjc⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨hjb, hjf⟩ := Finset.mem_sdiff.mp hjc
    exact Finset.mem_sdiff.mpr ⟨mem_selected.mpr (hsub c hc (mem_selected.mp hjb)), hjf⟩
  unfold corrCubeKin corrKin
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ g.kinetic_pos.le
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (u.nonneg i)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun σ _ => hwave (u.wave i) a σ

lemma multi_cube_svsT [NeZero ν] {g : Gas d} {h δ₀ C_cube : ℝ} (hδ₀ : 0 < δ₀)
    {u : Canonical g (cube d ((ν : ℝ) * h)) n} {S_A : ℝ}
    {A : Finset (Block d ν)} {E : Set (Pt d)} {w : Mask d} {v : Pt d → ℝ}
    {cov : Finset (Site d)}
    (hsub : ∀ c ∈ cov, box δ₀ c ⊆ region h (A.image torLift))
    (red : CorridorReduction g h δ₀ u S_A A E w v C_cube cov) :
    g.T * (∑ c ∈ cov, red.S_cube c) - corrKin g (region h (A.image torLift)) w u ≤
      C_cube * (cov.card : ℝ) := by
  have hsum := Finset.sum_le_sum fun c hc => red.cube_svsT c hc
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_comm] at hsum
  have hkin := sum_corrCubeKin_le_corrKin hδ₀ (measurable_region h _) w u cov hsub
  linarith

/-! ## Step 2: Exact small-cube covers (`box δ₀ c ⊆ D`, `δ₀ ∈ [1, 2]`) for corridor strips -/

def faceCoverPrice (d : ℕ) (R : ℝ) : ℝ := (2 * R + 12) * (3 : ℝ) ^ (d - 1)
def cellCoverPrice (d : ℕ) (R : ℝ) : ℝ := 2 * (d : ℝ) * faceCoverPrice d R

/-- Small cube side `δ₀ = h / ⌊h⌋₊ ∈ [1, 2]` dividing `h` into `⌊h⌋₊` equal intervals. -/
def smallSide (h : ℝ) : ℝ := h / ((⌊h⌋₊ : ℕ) : ℝ)

lemma smallSide_bounds {h : ℝ} (hh : 1 ≤ h) :
    1 ≤ smallSide h ∧ smallSide h ≤ 2 ∧ ((⌊h⌋₊ : ℕ) : ℝ) * smallSide h = h := by
  have hq1 : 1 ≤ ⌊h⌋₊ := Nat.le_floor (by simpa using hh)
  have hq_pos : (0 : ℝ) < (⌊h⌋₊ : ℕ) := by exact_mod_cast (show 0 < ⌊h⌋₊ by omega)
  have hq_le : ((⌊h⌋₊ : ℕ) : ℝ) ≤ h := Nat.floor_le (by linarith)
  have hlt : h < ((⌊h⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one h
  have hq1R : (1 : ℝ) ≤ (⌊h⌋₊ : ℕ) := by exact_mod_cast hq1
  refine ⟨?_, ?_, mul_div_cancel₀ h hq_pos.ne'⟩
  · unfold smallSide; rw [one_le_div hq_pos]; exact hq_le
  · unfold smallSide; rw [div_le_iff₀ hq_pos]; linarith

lemma small_box_sub_block {h : ℝ} (hh : 1 ≤ h) {b : Site d} {y : Pt d} (hy : y ∈ box h b) :
    let δ₀ := smallSide h
    let c : Site d := fun a => ⌊y a / δ₀⌋
    y ∈ box δ₀ c ∧ box δ₀ c ⊆ box h b := by
  intro δ₀ c
  obtain ⟨hδ1, _, hqδ⟩ := smallSide_bounds hh
  have hδ0 : 0 < δ₀ := zero_lt_one.trans_le hδ1
  have hy_in : y ∈ box δ₀ c := by
    intro a _
    simp only [c, mem_Ico]
    constructor
    · exact (le_div_iff₀' hδ0).mp (Int.floor_le (y a / δ₀))
    · have h1 := Int.lt_floor_add_one (y a / δ₀)
      have h2 := (div_lt_iff₀' hδ0).mp h1
      linarith
  refine ⟨hy_in, fun z hz a _ => ?_⟩
  have hya := hy a (mem_univ a)
  have hza := hz a (mem_univ a)
  simp only [mem_Ico] at hya hza ⊢
  let q : ℤ := (⌊h⌋₊ : ℕ)
  have hq_eq : h = δ₀ * (q : ℝ) := by
    have : (q : ℝ) = ((⌊h⌋₊ : ℕ) : ℝ) := by simp [q]
    rw [this, mul_comm]; exact hqδ.symm
  have hlo : q * b a ≤ c a := by
    apply Int.le_floor.mpr
    rw [le_div_iff₀' hδ0, Int.cast_mul, ← mul_assoc, ← hq_eq]
    exact hya.1
  have hhi : c a + 1 ≤ q * b a + q := by
    have hlt_int : c a < q * b a + q := by
      rw [Int.floor_lt, div_lt_iff₀' hδ0, Int.cast_add, Int.cast_mul, mul_add, ← mul_assoc, ← hq_eq]
      linarith [hya.2]
    omega
  have hloR : (q : ℝ) * (b a : ℝ) ≤ (c a : ℝ) := by exact_mod_cast hlo
  have hhiR : (c a : ℝ) + 1 ≤ (q : ℝ) * (b a : ℝ) + (q : ℝ) := by exact_mod_cast hhi
  constructor
  · have := mul_le_mul_of_nonneg_left hloR hδ0.le
    rw [← mul_assoc, ← hq_eq] at this
    linarith
  · have := mul_le_mul_of_nonneg_left hhiR hδ0.le
    rw [mul_add, mul_add, ← mul_assoc, ← hq_eq] at this
    linarith

lemma rect_small_cover {δ₀ : ℝ} (hδ1 : 1 ≤ δ₀) (v side : Pt d) (hside : ∀ a, 0 ≤ side a) :
    ∃ cov : Finset (Site d),
      (∀ y : Pt d, (∀ a, v a ≤ y a ∧ y a ≤ v a + side a) → (fun a => ⌊y a / δ₀⌋) ∈ cov) ∧
      (cov.card : ℝ) ≤ ∏ a : Fin d, (side a + 2) := by
  have hδ0 : 0 < δ₀ := zero_lt_one.trans_le hδ1
  let lo : Site d := fun a => ⌊v a / δ₀⌋
  let hi : Site d := fun a => ⌊(v a + side a) / δ₀⌋
  refine ⟨Finset.Icc lo hi, ?_, ?_⟩
  · intro y hy
    exact Finset.mem_Icc.mpr ⟨fun a => Int.floor_mono (div_le_div_of_nonneg_right (hy a).1 hδ0.le),
      fun a => Int.floor_mono (div_le_div_of_nonneg_right (hy a).2 hδ0.le)⟩
  · rw [Pi.card_Icc, Nat.cast_prod]
    gcongr with a _
    rw [Int.card_Icc]
    have hle : lo a ≤ hi a := Int.floor_mono (div_le_div_of_nonneg_right (by linarith [hside a]) hδ0.le)
    have hnn : 0 ≤ hi a + 1 - lo a := by omega
    have hcast : (((hi a + 1 - lo a).toNat : ℕ) : ℝ) = (hi a : ℝ) + 1 - (lo a : ℝ) := by
      have h1 : ((hi a + 1 - lo a).toNat : ℤ) = hi a + 1 - lo a := Int.toNat_of_nonneg hnn
      exact_mod_cast h1
    rw [hcast]
    have h1 : (hi a : ℝ) ≤ (v a + side a) / δ₀ := Int.floor_le _
    have h2 : v a / δ₀ - 1 < (lo a : ℝ) := Int.sub_one_lt_floor _
    have h3 : (v a + side a) / δ₀ - v a / δ₀ = side a / δ₀ := by ring
    have h4 : side a / δ₀ ≤ side a := div_le_self (hside a) hδ1
    linarith

lemma slab_small_cover {R h : ℝ} (hR : 0 ≤ R) (hh : 1 ≤ h) (b : Site d) (j : Fin d) (high : Bool) :
    ∃ cov : Finset (Site d),
      (∀ y ∈ slab h (R + 5) b j high, (fun a => ⌊y a / smallSide h⌋) ∈ cov) ∧
      (cov.card : ℝ) ≤ faceCoverPrice d R * h ^ (d - 1) := by
  have hδ1 : 1 ≤ smallSide h := (smallSide_bounds hh).1
  let v : Pt d := fun i => if i = j then face h b j high - (R + 5) else h * b i
  let side : Pt d := fun i => if i = j then 2 * (R + 5) else h
  have hs : ∀ i, 0 ≤ side i := fun i => by unfold side; split_ifs <;> positivity
  obtain ⟨cov, hcov, hcard⟩ := rect_small_cover hδ1 v side hs
  refine ⟨cov, fun y hy => hcov y fun k => ?_, ?_⟩
  · obtain ⟨hb, ha⟩ := hy
    by_cases he : k = j
    · subst k; simp only [v, side, ite_true]
      constructor <;> linarith [(abs_le.mp ha).1, (abs_le.mp ha).2]
    · simp only [v, side, he, ite_false]
      obtain ⟨h0, h1⟩ := hb k (mem_univ k)
      exact ⟨h0, h1.le⟩
  · refine hcard.trans ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have hrest : (∏ i ∈ Finset.univ.erase j, (side i + 2)) = (h + 2) ^ (d - 1) := by
      calc _ = ∏ _i ∈ Finset.univ.erase j, (h + 2) :=
            Finset.prod_congr rfl fun i hi => by simp [side, (Finset.mem_erase.mp hi).1]
        _ = _ := by simp
    rw [hrest, show side j + 2 = 2 * R + 12 by simp [side]; ring, faceCoverPrice, mul_assoc, ← mul_pow]
    have h3 : h + 2 ≤ 3 * h := by linarith
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 (d - 1)) (by linarith)

lemma region_strip_small_cover {R h : ℝ} (hR : 0 ≤ R) (hh : R + 5 ≤ h)
    {S : Finset (Site d)} (hn : (region h S)ᶜ.Nonempty) :
    ∃ cov : Finset (Site d),
      (∀ c ∈ cov, box (smallSide h) c ⊆ region h S) ∧
      stripSet (region h S) R ⊆ ⋃ c ∈ cov, box (smallSide h) c ∧
      (cov.card : ℝ) ≤ ((boundaryCells S).card : ℝ) * (cellCoverPrice d R * h ^ (d - 1)) := by
  classical
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := zero_lt_one.trans_le hh1
  let T := (boundaryCells S) ×ˢ (Finset.univ : Finset (Fin d × Bool))
  choose cov_sl hcov_sl hcard_sl using fun t : Site d × Fin d × Bool =>
    slab_small_cover hR hh1 t.1 t.2.1 t.2.2
  let cov_raw : Finset (Site d) := T.biUnion cov_sl
  let cov : Finset (Site d) := cov_raw.filter fun c => box (smallSide h) c ⊆ region h S
  refine ⟨cov, fun c hc => (Finset.mem_filter.mp hc).2, ?_, ?_⟩
  · intro y hy
    obtain ⟨b, hb, j, high, hys⟩ := strip_covered hh0 hh hn hy
    have hmem_raw : (fun a => ⌊y a / smallSide h⌋) ∈ cov_raw :=
      Finset.mem_biUnion.mpr ⟨(b, j, high), Finset.mem_product.mpr ⟨hb, Finset.mem_univ _⟩,
        hcov_sl (b, j, high) y hys⟩
    obtain ⟨b', hb', hyb'⟩ := mem_iUnion₂.mp hy.1
    obtain ⟨hy_in, hsub_b'⟩ := small_box_sub_block hh1 hyb'
    have hsub_reg : box (smallSide h) (fun a => ⌊y a / smallSide h⌋) ⊆ region h S :=
      hsub_b'.trans fun z hz => mem_iUnion₂.mpr ⟨b', hb', hz⟩
    exact mem_iUnion₂.mpr ⟨fun a => ⌊y a / smallSide h⌋, Finset.mem_filter.mpr ⟨hmem_raw, hsub_reg⟩, hy_in⟩
  · calc (cov.card : ℝ)
        ≤ (cov_raw.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ ∑ t ∈ T, ((cov_sl t).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ T, faceCoverPrice d R * h ^ (d - 1) := Finset.sum_le_sum fun t _ => hcard_sl t
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          simp only [T, Finset.card_product, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, cellCoverPrice]
          ring

lemma mask_corridor_sub_strip {B_p R : ℝ} (hB : ProfileBound B_p) (D : Set (Pt d)) :
    {y ∈ D | (Corridor.mask hB D R).u false y ≠ 0} ⊆ stripSet D R := by
  rintro y ⟨hyD, hne⟩
  exact ⟨hyD, fun hdeep => hne (fall_zero _ (depth_big hdeep).le)⟩

lemma unionMask_corridor_sub {ι : Type*} [Fintype ι] {B_p R : ℝ} (hB : ProfileBound B_p)
    (D : ι → Set (Pt d)) (hR : 0 ≤ R) (hdisj : ∀ i j, i ≠ j → Disjoint (D i) (D j)) :
    {y ∈ ⋃ i, D i | (unionMask hB D hR hdisj).u false y ≠ 0} ⊆ ⋃ i, stripSet (D i) R := by
  rintro y ⟨hy, hne⟩
  obtain ⟨i, hyi⟩ := mem_iUnion.mp hy
  have hfi : (Corridor.mask hB (D i) R).u false y ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ i)
  exact mem_iUnion.mpr ⟨i, mask_corridor_sub_strip hB (D i) ⟨hyi, hfi⟩⟩

/-! ## Step 3: Single-block positive-temperature bound (Lemmas 2.1 + 2.2(a)) -/

/-- Convert a `Fock.CorridorBlock` for `g.φ` into a `Modes.Block` to reuse `Modes.Block.bound`. -/
def CorridorBlock.toModesBlock {g : Gas d} {E : Set (Pt d)} {h : ℝ} {ν k : ℕ}
    (b : CorridorBlock g E g.φ h ν k) : Modes.Block g E k where
  Index := b.Index
  count := b.count
  p := b.p
  pos := b.pos
  le_one := b.le_one
  vec := b.vec
  unit := b.unit
  orth := b.orth
  mass := b.mass
  energy := b.energy
  trace := b.trace
  form := b.form

lemma single_block_thermal [NeZero ν] {g : Gas d} (hT : 0 < g.T) {h δ₀ : ℝ} (hh : g.r + 5 ≤ h)
    (hδ₀ : 0 < δ₀) {B_p C_svs : ℝ} (hB : ProfileBound B_p) (hCsvs : 0 < C_svs)
    (st : Canonical g (cube d ((ν : ℝ) * h)) n) (b : Block d ν) (S_b : ℝ)
    (cov : Finset (Site d))
    (hcov_in : ∀ c ∈ cov, box δ₀ c ⊆ region h (({b} : Finset (Block d ν)).image torLift))
    (hcov_card : (cov.card : ℝ) ≤ cellCoverPrice d g.r * h ^ (d - 1))
    (red : CorridorReduction g h δ₀ st S_b {b} (deep (box h (torLift b)) g.r)
      (Corridor.mask hB (box h (torLift b)) g.r) g.φ C_svs cov)
    (c_floor : ℕ → ℝ) (Lc : ℝ) (hLc : 0 ≤ Lc)
    (hcf_pay : ∀ k, ∀ w : Canonical g (cube d h) k, w.payoff g.φ 0 ≤ -c_floor k)
    (hcf_lip : ∀ k₁ k₂ : ℕ, |c_floor k₁ - c_floor k₂| ≤ Lc * |(k₁ : ℝ) - k₂|) :
    let C_single_T :=
      (siteBound d g.short.finiteRange.choose g.r + g.K * slopeCost d B_p + 1) * cellPrice d g.r +
      C_svs * cellCoverPrice d g.r +
      g.T * (Real.log (Canonical.scale d) + (d : ℝ))
    g.T * S_b - (∑ i, st.p i * blockKin g h (st.wave i) b) +
      (1 / 2) * (∑ i, st.p i * Slice.meanPotential (st.wave i) (links g.φ h (torLift b) (torLift b))) ≤
      -(∑ i, st.p i * Slice.meanPotential (st.wave i) (fun y => c_floor (occupants h (torLift b) y).card)) +
        C_single_T * (1 + Lc) * h ^ (d - 1) := by
  classical
  intro C_single_T
  have hr0 : 0 ≤ g.r := zero_le_one.trans g.short.one_le
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := zero_lt_one.trans_le hh1
  have hBφ := g.short.finiteRange.choose_spec
  have hrow_φ : RowBound g.φ (siteBound d g.short.finiteRange.choose g.r) := row_bound hBφ
  have hCφ_nn : 0 ≤ siteBound d g.short.finiteRange.choose g.r := siteBound_nonneg d _ g.r
  let D_b : Set (Pt d) := box h (torLift b)
  let E_b : Set (Pt d) := deep D_b g.r
  let m_b : ℝ := cellPrice d g.r * h ^ (d - 1)
  let k_b : ℝ := m_b * slopeCost d B_p
  let w : Mask d := Corridor.mask hB D_b g.r
  have hreg_eq : region h (({b} : Finset (Block d ν)).image torLift) = D_b := by
    simp [region, D_b]
  have hfits : w.Fits D_b E_b m_b k_b :=
    mask_fits hB hr0 (measurable_box h (torLift b)) (single_strip g.dim hr0 hh (torLift b))
  -- 1. Total mass of red.kept is 1
  have hmass_tot : ∑ k : Fin (n + 1), (red.kept k).mass = 1 := by
    have h1 := red.law (fun _ => 1)
    simp only [mul_one, (Corridor.mask hB (box h (torLift b)) g.r).mass, fun i => (st.unit i).1, st.trace] at h1
    exact h1
  -- 2. Sector entropy + energy bound from Modes.Block.bound
  let M : ℕ := packingCount d h
  let V : ℝ := Canonical.scale d * h ^ d
  have hV_ge : (M : ℝ) + 1 ≤ V := Canonical.sectors_le hh1
  have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV_ge
  have hM_cap (k : ℕ) (χ : Sector g k) (hχ : g.normalized E_b χ) : k ≤ M := by
    have hsh := normalized_mono (normalized_shift hχ (-(Glue.vector h (torLift b)))) (deep_cube hr0)
    have hsub : cube d (h - g.r) ⊆ cube d h := fun y hy a _ =>
      ⟨(hy a (mem_univ _)).1, (hy a (mem_univ _)).2.trans_le (by linarith)⟩
    exact Packing.particles_le_packingCount (normalized_mono hsh hsub)
  have hcf_E (k : ℕ) (v : Canonical g E_b k) : v.payoff g.φ 0 ≤ -c_floor k := by
    have hsub : translated E_b (-(Glue.vector h (torLift b))) ⊆ cube d h :=
      (deep_cube hr0).trans fun y hy a _ =>
        ⟨(hy a (mem_univ _)).1, (hy a (mem_univ _)).2.trans_le (by linarith)⟩
    have hp := hcf_pay k ((v.shift (-(Glue.vector h (torLift b)))).mono hsub)
    have hmono : ((v.shift (-(Glue.vector h (torLift b)))).mono hsub).payoff g.φ 0 =
        (v.shift (-(Glue.vector h (torLift b)))).payoff g.φ 0 := rfl
    rw [hmono, Canonical.shift_payoff] at hp
    exact hp
  have hent_le : g.T * S_b ≤
      g.T * (∑ c ∈ cov, red.S_cube c) + (∑ k, (red.kept k).energy) -
        (∑ k, (red.kept k).mass * c_floor k.val) + g.T * Real.log V := by
    rw [← le_div_iff₀' hT]
    refine le_of_forall_lt_imp_le_of_dense fun s hs => ?_
    obtain ⟨F, hF⟩ := red.subadd s hs
    rw [le_div_iff₀' hT]
    have hF_mul := mul_le_mul_of_nonneg_left hF hT.le
    rw [mul_add] at hF_mul
    let A := Finset.univ.filter fun k : Fin (n + 1) => k.val ≤ M
    have hA : A.card ≤ M + 1 := by
      let f : ↥A → Fin (M + 1) := fun i => ⟨i.val.val, Nat.lt_succ_of_le (Finset.mem_filter.mp i.property).2⟩
      have hf' : Function.Injective f := fun a b he =>
        Subtype.ext (Fin.ext (by simpa [f] using congrArg Fin.val he))
      simpa using Fintype.card_le_of_injective f hf'
    have he (k : Fin (n + 1)) :
        g.T * (∑ r ∈ F k, Real.negMulLog ((red.kept k).p r)) ≤
          (red.kept k).energy - (red.kept k).mass * c_floor k.val +
          g.T * ((red.kept k).mass * Real.log V + ((if k ∈ A then V⁻¹ else 0) - (red.kept k).mass)) := by
      by_cases hk : k ∈ A
      · rw [ite_eq_left hk]
        exact (CorridorBlock.toModesBlock (red.kept k)).bound hV_pos (hcf_E k.val) (F k)
      · have hem : IsEmpty (red.kept k).Index := ⟨fun r => hk
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hM_cap k.val _ ((red.kept k).unit r)⟩)⟩
        obtain ⟨h1, h2⟩ := (CorridorBlock.toModesBlock (red.kept k)).empty hem
        have hs0 : F k = ∅ := Finset.eq_empty_of_forall_notMem fun r _ => isEmptyElim r
        have h1' : (red.kept k).mass = 0 := h1
        have h2' : (red.kept k).energy = 0 := h2
        simp [hs0, hk, h1', h2']
    have hb := Finset.sum_le_sum (s := Finset.univ) fun k _ => he k
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hmass_tot, one_mul] at hb
    have hcard : (A.card : ℝ) * V⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hV_pos]
      exact le_trans (by exact_mod_cast hA) hV_ge
    linarith [hF_mul, hb, mul_le_mul_of_nonneg_left hcard hT.le]
  -- 3. Connect ∑ k, (red.kept k).energy to -∑ i, st.p i * w.payoff g g.φ 0 (st.wave i)
  have henergy_eq : ∑ k, (red.kept k).energy = -(∑ i, st.p i * w.payoff g g.φ 0 (st.wave i)) := by
    rw [red.localForm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Mask.payoff Kac.share
    simp only [zero_mul, zero_sub, Finset.sum_neg_distrib, mul_neg, neg_neg]
    rfl
  -- 4. Connect sharp g g.φ 0 (st.wave i) D_b to -blockKin + (1/2) * links
  have hsharp_eq : ∑ i, st.p i * sharp g g.φ 0 (st.wave i) D_b =
      -(∑ i, st.p i * blockKin g h (st.wave i) b) +
      (1 / 2) * (∑ i, st.p i * Slice.meanPotential (st.wave i) (links g.φ h (torLift b) (torLift b))) := by
    have hi (i : st.Index) : sharp g g.φ 0 (st.wave i) D_b =
        -blockKin g h (st.wave i) b +
        (1 / 2) * Slice.meanPotential (st.wave i) (links g.φ h (torLift b) (torLift b)) := by
      have hcore : Core (st.wave i) := fun σ => ((st.unit i).2.1 σ).mono fun _ hy hne => (hy hne).1
      have h1 := sharp_eq_block_sum (μ := 0) g.short hh0 (st.wave i) hcore {b}
      rw [hreg_eq] at h1
      simpa [D_b] using h1
    simp_rw [hi, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  -- 5. Combine with corridor_energy_with_kin and multi_cube_svsT!
  have hcor := corridor_energy_with_kin (μ := 0) hfits g.short st hCφ_nn hrow_φ
  rw [abs_zero, zero_add] at hcor
  have hsvs := multi_cube_svsT hδ₀ hcov_in red
  rw [hreg_eq] at hsvs
  -- 6. Lipschitz particle-removal bound on -∑ k, (red.kept k).mass * c_floor k.val
  have hcf_le : -(∑ k, (red.kept k).mass * c_floor k.val) ≤
      -(∑ i, st.p i * Slice.meanPotential (st.wave i) (fun y => c_floor (occupants h (torLift b) y).card)) +
      Lc * m_b := by
    rw [red.law c_floor]
    have hi_le (i : st.Index) :
        -(∑ a : Fin n → Bool, (w.piece (st.wave i) a).mass * c_floor (fiber a true).card) ≤
        -Slice.meanPotential (st.wave i) (fun y => c_floor (occupants h (torLift b) y).card) + Lc * m_b := by
      let φ := st.wave i
      have hφ := st.unit i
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
      have hlhs : -(∑ a : Fin n → Bool, (w.piece φ a).mass * c_floor (fiber a true).card) =
          ∑ σ, ∫ y, (∑ a, (-c_floor (fiber a true).card) * ‖(w.piece φ a).val σ y‖ ^ 2) := by
        rw [← Finset.sum_neg_distrib]
        have h1 : ∑ a : Fin n → Bool, -((w.piece φ a).mass * c_floor (fiber a true).card) =
            ∑ a : Fin n → Bool, (-c_floor (fiber a true).card) * (w.piece φ a).mass :=
          Finset.sum_congr rfl fun a _ => by ring
        rw [h1]; unfold Wave.mass; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp_rw [← integral_const_mul]
        rw [← integral_finsetSum _ fun a _ => (Packing.integrable_norm_sq (w.piece φ a) σ).const_mul _]
      have hrhs : -Slice.meanPotential φ (fun y => c_floor (occupants h (torLift b) y).card) + Lc * m_b =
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
        rw [show ∑ σ, ∫ y, ‖φ.val σ y‖ ^ 2 = 1 from hφ.1, mul_one]
      rw [hlhs, hrhs]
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
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hi_le i) (st.nonneg i)
    simp only [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
      st.trace, one_mul] at hsum
    exact hsum
  -- 7. Bound g.T * log V ≤ g.T * (log (scale d) + d) * h^(d - 1)
  have hlogV : g.T * Real.log V ≤ g.T * (Real.log (Canonical.scale d) + (d : ℝ)) * h ^ (d - 1) := by
    have hsc_pos : 0 < Canonical.scale d := by unfold Canonical.scale; positivity
    have hsc_ge1 : 1 ≤ Canonical.scale d := by unfold Canonical.scale; linarith [show (0 : ℝ) ≤ ((d : ℝ) + 3) ^ d by positivity]
    have hlog_sc_nn : 0 ≤ Real.log (Canonical.scale d) := Real.log_nonneg hsc_ge1
    have hhd_ge1 : 1 ≤ h ^ (d - 1) := one_le_pow₀ hh1
    have hlogh : Real.log h ≤ h ^ (d - 1) := by
      have h1 : Real.log h ≤ h := (Real.log_le_sub_one_of_pos hh0).trans (by linarith)
      have h2 : h ≤ h ^ (d - 1) := by
        have hd1 : 1 ≤ d - 1 := by have := g.dim; omega
        calc h = h ^ 1 := (pow_one h).symm
          _ ≤ h ^ (d - 1) := pow_le_pow_right₀ hh1 hd1
      exact h1.trans h2
    have hlog_eq : Real.log V = Real.log (Canonical.scale d) + (d : ℝ) * Real.log h := by
      unfold V; rw [Real.log_mul hsc_pos.ne' (pow_pos hh0 d).ne', Real.log_pow]
    rw [hlog_eq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hT.le
    have h1 : Real.log (Canonical.scale d) ≤ Real.log (Canonical.scale d) * h ^ (d - 1) :=
      le_mul_of_one_le_right hlog_sc_nn hhd_ge1
    have h2 : (d : ℝ) * Real.log h ≤ (d : ℝ) * h ^ (d - 1) :=
      mul_le_mul_of_nonneg_left hlogh (Nat.cast_nonneg d)
    linarith
  -- 8. Collect all error terms!
  have hC_ge :
      siteBound d g.short.finiteRange.choose g.r * m_b + g.K * k_b + Lc * m_b +
        C_svs * (cov.card : ℝ) + g.T * (Real.log (Canonical.scale d) + (d : ℝ)) * h ^ (d - 1) ≤
      C_single_T * (1 + Lc) * h ^ (d - 1) := by
    have hsc_ge1 : 1 ≤ Canonical.scale d := by unfold Canonical.scale; linarith [show (0 : ℝ) ≤ ((d : ℝ) + 3) ^ d by positivity]
    have hlog_nn : 0 ≤ g.T * (Real.log (Canonical.scale d) + (d : ℝ)) :=
      mul_nonneg hT.le (add_nonneg (Real.log_nonneg hsc_ge1) (Nat.cast_nonneg d))
    have hcp_nn : 0 ≤ cellPrice d g.r * h ^ (d - 1) := by unfold cellPrice facePrice; positivity
    have hccp_nn : 0 ≤ cellCoverPrice d g.r * h ^ (d - 1) := by unfold cellCoverPrice faceCoverPrice; positivity
    have hsc_nn : 0 ≤ g.K * slopeCost d B_p := by unfold slopeCost; have := g.kinetic_pos; positivity
    have hhd_nn : 0 ≤ h ^ (d - 1) := by positivity
    have hcov_mul : C_svs * (cov.card : ℝ) ≤ C_svs * cellCoverPrice d g.r * h ^ (d - 1) := by
      have := mul_le_mul_of_nonneg_left hcov_card hCsvs.le; linarith
    unfold C_single_T m_b k_b
    nlinarith [mul_nonneg hCφ_nn hLc, mul_nonneg hsc_nn hLc, mul_nonneg hCsvs.le hccp_nn,
      mul_nonneg hlog_nn hhd_nn, mul_nonneg hLc hccp_nn, mul_nonneg hLc (mul_nonneg hlog_nn hhd_nn),
      mul_nonneg hLc hhd_nn]
  linarith [hent_le, henergy_eq, hsharp_eq, hcor, hsvs, hcf_le, hlogV, hC_ge]

/-! ## Step 4: Finite Grand-Canonical States (`Grand`) and Tensor Products -/

/-- A finite-rank grand-canonical trial state on a region `A ⊆ ℝ^d` with flat finite index.
Distinct particle-number sectors are orthogonal in Fock space; eigenvectors sharing the
same particle number are orthogonal in `Sector g k`. -/
structure Grand {d : ℕ} (g : Gas d) (A : Set (Pt d)) where
  Index : Type
  [finite : Fintype Index]
  num : Index → ℕ
  wave : ∀ i, Sector g (num i)
  p : Index → ℝ
  unit : ∀ i, g.normalized A (wave i)
  orth : ∀ i j, i ≠ j → (h : num i = num j) → (wave i).overlap (h ▸ wave j) = 0
  nonneg : ∀ i, 0 ≤ p i
  trace : ∑ i, p i = 1

attribute [instance] Grand.finite

namespace Grand

def payoff {g : Gas d} {A : Set (Pt d)} (W : Grand g A) (v : Pt d → ℝ) (μ : ℝ) : ℝ :=
  ∑ i, (W.p i * (μ * (W.num i : ℝ) - g.energy v (W.wave i)) + g.T * Real.negMulLog (W.p i))

def amount {g : Gas d} {A : Set (Pt d)} (W : Grand g A) (h : ℝ) (c : Cell d ν) : ℝ :=
  ∑ i, W.p i * Tensor.observed (W.wave i) (unitCell h c)

def mono {g : Gas d} {A B : Set (Pt d)} (W : Grand g A) (hAB : A ⊆ B) : Grand g B :=
  { W with unit := fun i => normalized_mono (W.unit i) hAB }

lemma mono_payoff {g : Gas d} {A B : Set (Pt d)} (W : Grand g A) (hAB : A ⊆ B) (v : Pt d → ℝ) (μ : ℝ) :
    (W.mono hAB).payoff v μ = W.payoff v μ := rfl

/-- Vacuum grand-canonical state on any region `A`. -/
def vac (g : Gas d) (A : Set (Pt d)) : Grand g A where
  Index := Unit
  num _ := 0
  wave _ := _root_.QuantumVDW.vacuum g
  p _ := 1
  unit _ := vacuum_unit g A
  orth _ _ hne _ := False.elim (hne (Subsingleton.elim _ _))
  nonneg _ := zero_le_one
  trace := by simp

lemma vac_payoff (g : Gas d) (A : Set (Pt d)) (v : Pt d → ℝ) (μ : ℝ) :
    (vac g A).payoff v μ = 0 := by
  change (∑ _ : Unit, ((1 : ℝ) * (μ * (0 : ℕ) - g.energy v (_root_.QuantumVDW.vacuum g)) + g.T * Real.negMulLog 1)) = 0
  rw [vacuum_energy]; simp

lemma vac_amount (g : Gas d) (A : Set (Pt d)) (h : ℝ) (c : Cell d ν) :
    (vac g A).amount h c = 0 := by
  change (∑ _ : Unit, (1 : ℝ) * Tensor.observed (_root_.QuantumVDW.vacuum g) (unitCell h c)) = 0
  simp [Tensor.observed, Slice.meanPotential, Tensor.site]

private lemma eqRec_normalized {g : Gas d} {A : Set (Pt d)} {a b : ℕ} (h : a = b) (ψ : Sector g a) :
    g.normalized A (h ▸ ψ) ↔ g.normalized A ψ := by subst h; rfl

private lemma eqRec_normalized_symm {g : Gas d} {A : Set (Pt d)} {a b : ℕ} (h : a = b) (ψ : Sector g b) :
    g.normalized A (h ▸ ψ) ↔ g.normalized A ψ := by subst h; rfl

private lemma eqRec_energy {g : Gas d} {v : Pt d → ℝ} {a b : ℕ} (h : a = b) (ψ : Sector g a) :
    g.energy v (h ▸ ψ) = g.energy v ψ := by subst h; rfl

private lemma eqRec_overlap {g : Gas d} {a b c : ℕ} (ha : a = c) (hb : b = c)
    (ψ : Sector g a) (χ : Sector g b) :
    (ha ▸ ψ).overlap (hb ▸ χ) = ψ.overlap ((ha.trans hb.symm) ▸ χ) := by
  subst ha; subst hb; rfl

private lemma eqRec_apply_sector {g : Gas d} {a b : ℕ} (h : a = b)
    (F : ∀ k, Sector g k → Sector g k) (ψ : Sector g b) :
    (h ▸ F b ψ) = F a (h ▸ ψ) := by subst h; rfl

private lemma eqRec_count_product {g : Gas d} {A B : Set (Pt d)} {n₁ m₁ n₂ m₂ : ℕ}
    (hAB : Disjoint A B) (h : n₁ + m₁ = n₂ + m₂)
    {ψ₂ : Sector g n₂} {χ₂ : Sector g m₂}
    (hψ₂ : g.normalized A ψ₂) (hχ₂ : g.normalized B χ₂)
    (σ : Fin (g.spin ^ (n₁ + m₁))) :
    ∀ᵐ x : Position d (n₁ + m₁),
      (h ▸ Tensor.product g ψ₂ χ₂).val σ x ≠ 0 → Nat.card {i // x i ∈ A} = n₂ := by
  generalize hN : n₁ + m₁ = N at h σ ⊢
  subst h
  exact Tensor.count_product hAB hψ₂ hχ₂ σ

/-- Every `Grand g (cube d L)` is an admissible `Mixture g L` competitor, with ZERO entropy loss. -/
theorem payoff_le {g : Gas d} {L : ℝ} {v : Pt d → ℝ} {μ : ℝ}
    (W : Grand g (cube d L)) (hb : BddAbove (payoffs g v μ L)) :
    W.payoff v μ ≤ g.tot v μ L := by
  classical
  let cut : ℕ := Finset.univ.sup W.num
  have hnum_le (i : W.Index) : W.num i ≤ cut := Finset.le_sup (Finset.mem_univ i)
  let sectorIdx (k : Fin (cut + 1)) := {i : W.Index // W.num i = k.val}
  let castWave (k : Fin (cut + 1)) (i : sectorIdx k) : Sector g k.val := i.property ▸ W.wave i.val
  have hcast_unit (k : Fin (cut + 1)) (i : sectorIdx k) : g.normalized (cube d L) (castWave k i) :=
    (eqRec_normalized i.property (W.wave i.val)).mpr (W.unit i.val)
  have hcast_orth (k : Fin (cut + 1)) (i j : sectorIdx k) (hne : i ≠ j) :
      (castWave k i).overlap (castWave k j) = 0 := by
    have hne' : i.val ≠ j.val := fun h => hne (Subtype.ext h)
    rw [eqRec_overlap i.property j.property]
    exact W.orth i.val j.val hne' (i.property.trans j.property.symm)
  have hcast_inj (k : Fin (cut + 1)) : Function.Injective (castWave k) := by
    intro i j heq
    by_contra hne
    have h := hcast_orth k i j hne
    rw [heq, Canonical.self_overlap, (hcast_unit k j).1] at h
    simp at h
  have hcast_energy (k : Fin (cut + 1)) (i : sectorIdx k) :
      g.energy v (castWave k i) = g.energy v (W.wave i.val) :=
    eqRec_energy i.property (W.wave i.val)
  let fam (k : Fin (cut + 1)) : Finset (Sector g k.val) := Finset.univ.image (castWave k)
  let wt (k : Fin (cut + 1)) : Sector g k.val → ℝ :=
    Function.extend (castWave k) (fun i => W.p i.val) (fun _ => 0)
  have hwt (k : Fin (cut + 1)) (i : sectorIdx k) : wt k (castWave k i) = W.p i.val :=
    (hcast_inj k).extend_apply _ _ _
  let e_sig : (Σ k : Fin (cut + 1), sectorIdx k) ≃ W.Index :=
    { toFun := fun p => p.2.val
      invFun := fun i => ⟨⟨W.num i, Nat.lt_succ_of_le (hnum_le i)⟩, ⟨i, rfl⟩⟩
      left_inv := fun ⟨⟨kv, hkv⟩, ⟨i, hi⟩⟩ => by
        dsimp only at hi
        refine Sigma.ext (Fin.ext hi) ?_
        subst hi; exact HEq.rfl
      right_inv := fun _ => rfl }
  let mix : Mixture g L :=
    { cutoff := cut
      family := fam
      weight := wt
      nonneg := fun k φ hφ => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hφ
        rw [hwt]; exact W.nonneg i.val
      trace := by
        have hpart : ∑ k : Fin (cut + 1), ∑ φ ∈ fam k, wt k φ = ∑ i : W.Index, W.p i := by
          have hk (k : Fin (cut + 1)) : ∑ φ ∈ fam k, wt k φ = ∑ i : sectorIdx k, W.p i.val := by
            rw [Finset.sum_image (fun a _ b _ h => hcast_inj k h)]
            exact Finset.sum_congr rfl fun i _ => hwt k i
          simp_rw [hk]
          rw [← Equiv.sum_comp e_sig W.p, Fintype.sum_sigma]
          rfl
        rw [hpart, W.trace]
      vectors := fun k φ hφ => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hφ
        exact hcast_unit k i
      orthogonal := fun k φ hφ χ hχ hne => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hφ
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hχ
        exact hcast_orth k i j fun h => hne (congrArg (castWave k) h) }
  refine le_csSup hb ⟨mix, ?_⟩
  unfold Mixture.payoff Grand.payoff
  have hk (k : Fin (cut + 1)) :
      ∑ φ ∈ fam k, (wt k φ * (μ * (k.val : ℝ) - g.energy v φ) + g.T * Real.negMulLog (wt k φ)) =
      ∑ i : sectorIdx k, (W.p i.val * (μ * (W.num i.val : ℝ) - g.energy v (W.wave i.val)) +
        g.T * Real.negMulLog (W.p i.val)) := by
    rw [Finset.sum_image (fun a _ b _ h => hcast_inj k h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnum_eq : (k.val : ℝ) = (W.num i.val : ℝ) := by exact_mod_cast i.property.symm
    rw [hwt, hcast_energy, hnum_eq]
  refine (Finset.sum_congr rfl fun k _ => hk k).trans ?_
  rw [← Equiv.sum_comp e_sig (fun i => W.p i * (μ * (W.num i : ℝ) - g.energy v (W.wave i)) + g.T * Real.negMulLog (W.p i)),
    Fintype.sum_sigma]
  rfl

/-- Orthogonality of `Tensor.product` waves across both equal and unequal particle splits. -/
lemma tensor_product_orth {g : Gas d} {A B : Set (Pt d)} {n₁ m₁ n₂ m₂ : ℕ}
    (hAB : Disjoint A B) (h : n₁ + m₁ = n₂ + m₂)
    {ψ₁ : Sector g n₁} {χ₁ : Sector g m₁} {ψ₂ : Sector g n₂} {χ₂ : Sector g m₂}
    (hψ₁ : g.normalized A ψ₁) (hχ₁ : g.normalized B χ₁)
    (hψ₂ : g.normalized A ψ₂) (hχ₂ : g.normalized B χ₂)
    (horth : ∀ (h1 : n₁ = n₂) (h2 : m₁ = m₂),
      ψ₁.overlap (h1 ▸ ψ₂) = 0 ∨ χ₁.overlap (h2 ▸ χ₂) = 0) :
    (Tensor.product g ψ₁ χ₁).overlap (h ▸ Tensor.product g ψ₂ χ₂) = 0 := by
  by_cases h1 : n₁ = n₂
  · have h2 : m₁ = m₂ := by omega
    subst h1; subst h2
    rw [Tensor.overlap_product hAB hψ₁ hχ₁ hψ₂ hχ₂]
    rcases horth rfl rfl with ho | ho <;> simp [ho]
  · have hdisj_ae (σ : Fin (g.spin ^ (n₁ + m₁))) :
        ∀ᵐ x : Position d (n₁ + m₁),
          conj ((Tensor.product g ψ₁ χ₁).val σ x) * (h ▸ Tensor.product g ψ₂ χ₂).val σ x = 0 := by
      have hc1 := Tensor.count_product hAB hψ₁ hχ₁ σ
      have hc2 := eqRec_count_product hAB h hψ₂ hχ₂ σ
      filter_upwards [hc1, hc2] with x h1x h2x
      by_cases ha : (Tensor.product g ψ₁ χ₁).val σ x = 0
      · simp [ha]
      · by_cases hb : (h ▸ Tensor.product g ψ₂ χ₂).val σ x = 0
        · simp [hb]
        · exact False.elim (h1 ((h1x ha).symm.trans (h2x hb)))
    unfold Wave.overlap
    exact Finset.sum_eq_zero fun σ _ => integral_eq_zero_of_ae (hdisj_ae σ)

/-- Tensor product of two `Grand` states on `Apart A B g.r` regions. -/
def product {g : Gas d} {A B : Set (Pt d)} (W₁ : Grand g A) (W₂ : Grand g B)
    (hAB : Canonical.Apart A B g.r) : Grand g (A ∪ B) where
  Index := W₁.Index × W₂.Index
  num q := W₁.num q.1 + W₂.num q.2
  wave q := Tensor.product g (W₁.wave q.1) (W₂.wave q.2)
  p q := W₁.p q.1 * W₂.p q.2
  unit q := Tensor.normalized_product g.short.one_le hAB (W₁.unit q.1) (W₂.unit q.2)
  orth q₁ q₂ hne heq := by
    have hdisj : Disjoint A B :=
      (Tensor.disjoint_closure g.short.one_le hAB).mono subset_closure subset_closure
    refine tensor_product_orth hdisj heq (W₁.unit q₁.1) (W₂.unit q₁.2) (W₁.unit q₂.1) (W₂.unit q₂.2) ?_
    intro h1 h2
    by_cases hq1 : q₁.1 = q₂.1
    · have hq2 : q₁.2 ≠ q₂.2 := fun h => hne (Prod.ext hq1 h)
      exact Or.inr (W₂.orth q₁.2 q₂.2 hq2 h2)
    · exact Or.inl (W₁.orth q₁.1 q₂.1 hq1 h1)
  nonneg q := mul_nonneg (W₁.nonneg q.1) (W₂.nonneg q.2)
  trace := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, W₂.trace, mul_one, W₁.trace]

lemma product_amount [NeZero ν] {g : Gas d} {A B : Set (Pt d)}
    (W₁ : Grand g A) (W₂ : Grand g B) (hAB : Canonical.Apart A B g.r) (h : ℝ) (c : Cell d ν) :
    (W₁.product W₂ hAB).amount h c = W₁.amount h c + W₂.amount h c := by
  unfold Grand.amount product
  rw [Fintype.sum_prod_type]
  have hterm (i : W₁.Index) (j : W₂.Index) :
      Tensor.observed (Tensor.product g (W₁.wave i) (W₂.wave j)) (unitCell h c) =
      Tensor.observed (W₁.wave i) (unitCell h c) + Tensor.observed (W₂.wave j) (unitCell h c) := by
    have hpc := Canonical.product_count (Canonical.pure (W₁.unit i)) (Canonical.pure (W₂.unit j))
      g.short.one_le hAB (unitCell_bm h c)
    simp only [Canonical.count, Canonical.product, Canonical.pure, one_mul, mul_one] at hpc
    change (∑ _ : Unit × Unit, Tensor.observed (Tensor.product g (W₁.wave i) (W₂.wave j)) (unitCell h c)) =
      (∑ _ : Unit, Tensor.observed (W₁.wave i) (unitCell h c)) +
      (∑ _ : Unit, Tensor.observed (W₂.wave j) (unitCell h c)) at hpc
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_unit,
      mul_one, nsmul_eq_mul, Nat.cast_one, one_mul] using hpc
  simp_rw [hterm, mul_add, Finset.sum_add_distrib]
  have h1 : ∑ i : W₁.Index, ∑ j : W₂.Index, W₁.p i * W₂.p j * Tensor.observed (W₁.wave i) (unitCell h c) =
      ∑ i : W₁.Index, W₁.p i * Tensor.observed (W₁.wave i) (unitCell h c) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    calc ∑ j : W₂.Index, W₁.p i * W₂.p j * Tensor.observed (W₁.wave i) (unitCell h c)
        = (W₁.p i * Tensor.observed (W₁.wave i) (unitCell h c)) * ∑ j : W₂.Index, W₂.p j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [W₂.trace, mul_one]
  have h2 : ∑ i : W₁.Index, ∑ j : W₂.Index, W₁.p i * W₂.p j * Tensor.observed (W₂.wave j) (unitCell h c) =
      ∑ j : W₂.Index, W₂.p j * Tensor.observed (W₂.wave j) (unitCell h c) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    calc ∑ i : W₁.Index, W₁.p i * W₂.p j * Tensor.observed (W₂.wave j) (unitCell h c)
        = (W₂.p j * Tensor.observed (W₂.wave j) (unitCell h c)) * ∑ i : W₁.Index, W₁.p i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [W₁.trace, mul_one]
  rw [h1, h2]

/-- Grand-canonical tensor product lower bound with wrapped Kac cross-interaction and EXACT entropy additivity! -/
theorem product_payoff_wrap [NeZero ν] {g : Gas d} {A B : Set (Pt d)} {β γ h x : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hh : 1 ≤ h) (hν : 2 * (⌈1 / (γ * h)⌉₊ + 4) < ν)
    (W₁ : Grand g A) (W₂ : Grand g B) (hAB : Canonical.Apart A B g.r) :
    W₁.payoff (wrapPot g β γ ((ν : ℝ) * h)) x +
      W₂.payoff (wrapPot g β γ ((ν : ℝ) * h)) x +
      (torBetween (ν := ν) g β γ h (W₁.amount h) (W₂.amount h) +
        torBetween (ν := ν) g β γ h (W₂.amount h) (W₁.amount h)) / 2 ≤
    (W₁.product W₂ hAB).payoff (wrapPot g β γ ((ν : ℝ) * h)) x := by
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hv := wrapPot_short g hβ.le hγ (mul_pos (Nat.cast_pos.mpr (NeZero.pos ν)) hh0)
  have hpair (i : W₁.Index) (j : W₂.Index) :
      (x * (W₁.num i : ℝ) - g.energy (wrapPot g β γ ((ν : ℝ) * h)) (W₁.wave i)) +
      (x * (W₂.num j : ℝ) - g.energy (wrapPot g β γ ((ν : ℝ) * h)) (W₂.wave j)) +
      (torBetween (ν := ν) g β γ h (fun c => Tensor.observed (W₁.wave i) (unitCell h c))
          (fun c => Tensor.observed (W₂.wave j) (unitCell h c)) +
        torBetween (ν := ν) g β γ h (fun c => Tensor.observed (W₂.wave j) (unitCell h c))
          (fun c => Tensor.observed (W₁.wave i) (unitCell h c))) / 2 ≤
      x * ((W₁.num i + W₂.num j : ℕ) : ℝ) -
        g.energy (wrapPot g β γ ((ν : ℝ) * h)) (Tensor.product g (W₁.wave i) (W₂.wave j)) := by
    have hsg := Canonical.symmetric_gain (torBlockKernel (ν := ν) g β γ h)
      (Canonical.pure (W₁.unit i)) (Canonical.pure (W₂.unit j)) g.short.one_le hAB hv x
      (fun y₁ hy₁ y₂ hy₂ => tor_block_force g hβ hγ hh hν _ _ (hAB y₁ hy₁ y₂ hy₂))
      (fun y₂ hy₂ y₁ hy₁ => tor_block_force g hβ hγ hh hν _ _ (by rw [eucl_sub_comm]; exact hAB y₁ hy₁ y₂ hy₂))
    have hprod_pay : ((Canonical.pure (W₁.unit i)).product (Canonical.pure (W₂.unit j)) g.short.one_le hAB).payoff
        (wrapPot g β γ ((ν : ℝ) * h)) x =
        x * ((W₁.num i + W₂.num j : ℕ) : ℝ) -
          g.energy (wrapPot g β γ ((ν : ℝ) * h)) (Tensor.product g (W₁.wave i) (W₂.wave j)) := by
      have hsum_p (r : ℝ) :
          ∑ _ : ((Canonical.pure (W₁.unit i)).product (Canonical.pure (W₂.unit j)) g.short.one_le hAB).Index, r = r := by
        change ∑ _ : Unit × Unit, r = r; simp
      unfold Canonical.payoff
      simp only [Canonical.product, Canonical.pure, mul_one, one_mul, Real.negMulLog_one, mul_zero, add_zero]
      exact hsum_p _
    have hg1 : Canonical.gain (torBlockKernel (ν := ν) g β γ h)
        (Canonical.pure (W₁.unit i)) (Canonical.pure (W₂.unit j)) =
        torBetween (ν := ν) g β γ h (fun c => Tensor.observed (W₁.wave i) (unitCell h c))
          (fun c => Tensor.observed (W₂.wave j) (unitCell h c)) := by
      rw [Canonical.gain, Fintype.sum_prod_type]
      unfold torBetween torBlockKernel Canonical.count Canonical.pure
      refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
      change torLowKac g β γ h (cellToBlock c₂ - cellToBlock c₁) *
          ((∑ _ : Unit, (1 : ℝ) * Tensor.observed (W₁.wave i) (unitCell h c₁)) *
           (∑ _ : Unit, (1 : ℝ) * Tensor.observed (W₂.wave j) (unitCell h c₂))) = _
      simp
    have hg2 : Canonical.gain (torBlockKernel (ν := ν) g β γ h)
        (Canonical.pure (W₂.unit j)) (Canonical.pure (W₁.unit i)) =
        torBetween (ν := ν) g β γ h (fun c => Tensor.observed (W₂.wave j) (unitCell h c))
          (fun c => Tensor.observed (W₁.wave i) (unitCell h c)) := by
      rw [Canonical.gain, Fintype.sum_prod_type]
      unfold torBetween torBlockKernel Canonical.count Canonical.pure
      refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
      change torLowKac g β γ h (cellToBlock c₂ - cellToBlock c₁) *
          ((∑ _ : Unit, (1 : ℝ) * Tensor.observed (W₂.wave j) (unitCell h c₁)) *
           (∑ _ : Unit, (1 : ℝ) * Tensor.observed (W₁.wave i) (unitCell h c₂))) = _
      simp
    rw [Canonical.pure_payoff, Canonical.pure_payoff, hprod_pay, hg1, hg2] at hsg
    exact hsg
  -- Weight hpair by W₁.p i * W₂.p j and add g.T * negMulLog (W₁.p i * W₂.p j)!
  have hstep (i : W₁.Index) (j : W₂.Index) :
      W₂.p j * (W₁.p i * (x * (W₁.num i : ℝ) - g.energy (wrapPot g β γ ((ν : ℝ) * h)) (W₁.wave i)) +
          g.T * Real.negMulLog (W₁.p i)) +
      W₁.p i * (W₂.p j * (x * (W₂.num j : ℝ) - g.energy (wrapPot g β γ ((ν : ℝ) * h)) (W₂.wave j)) +
          g.T * Real.negMulLog (W₂.p j)) +
      (W₁.p i * W₂.p j) * ((torBetween (ν := ν) g β γ h (fun c => Tensor.observed (W₁.wave i) (unitCell h c))
            (fun c => Tensor.observed (W₂.wave j) (unitCell h c)) +
          torBetween (ν := ν) g β γ h (fun c => Tensor.observed (W₂.wave j) (unitCell h c))
            (fun c => Tensor.observed (W₁.wave i) (unitCell h c))) / 2) ≤
      W₁.p i * W₂.p j * (x * ((W₁.num i + W₂.num j : ℕ) : ℝ) -
          g.energy (wrapPot g β γ ((ν : ℝ) * h)) (Tensor.product g (W₁.wave i) (W₂.wave j))) +
        g.T * Real.negMulLog (W₁.p i * W₂.p j) := by
    rw [Real.negMulLog_mul]
    have hmul := mul_le_mul_of_nonneg_left (hpair i j) (mul_nonneg (W₁.nonneg i) (W₂.nonneg j))
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hstep i j
  have hbet_bilin : ∀ {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
      (p₁ : ι₁ → ℝ) (p₂ : ι₂ → ℝ) (a : ι₁ → Cell d ν → ℝ) (b : ι₂ → Cell d ν → ℝ),
      ∑ i : ι₁, ∑ j : ι₂, (p₁ i * p₂ j) * torBetween (ν := ν) g β γ h (a i) (b j) =
      torBetween (ν := ν) g β γ h (fun c => ∑ i, p₁ i * a i c) (fun c => ∑ j, p₂ j * b j c) := by
    intro ι₁ ι₂ _ _ p₁ p₂ a b
    unfold torBetween
    symm
    calc ∑ b₁ : Cell d ν, ∑ b₂ : Cell d ν,
          torLowKac g β γ h (cellToBlock b₂ - cellToBlock b₁) * ((∑ i, p₁ i * a i b₁) * (∑ j, p₂ j * b j b₂))
        = ∑ b₁ : Cell d ν, ∑ b₂ : Cell d ν, ∑ i : ι₁, ∑ j : ι₂,
          (p₁ i * p₂ j) * (torLowKac g β γ h (cellToBlock b₂ - cellToBlock b₁) * (a i b₁ * b j b₂)) := by
          refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : ι₁, ∑ j : ι₂, ∑ b₁ : Cell d ν, ∑ b₂ : Cell d ν,
          (p₁ i * p₂ j) * (torLowKac g β γ h (cellToBlock b₂ - cellToBlock b₁) * (a i b₁ * b j b₂)) := by
          have h1 : ∀ b₁ : Cell d ν,
              ∑ b₂ : Cell d ν, ∑ i : ι₁, ∑ j : ι₂,
                (p₁ i * p₂ j) * (torLowKac g β γ h (cellToBlock b₂ - cellToBlock b₁) * (a i b₁ * b j b₂)) =
              ∑ i : ι₁, ∑ j : ι₂, ∑ b₂ : Cell d ν,
                (p₁ i * p₂ j) * (torLowKac g β γ h (cellToBlock b₂ - cellToBlock b₁) * (a i b₁ * b j b₂)) := fun b₁ => by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
          simp_rw [h1]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : ι₁, ∑ j : ι₂, (p₁ i * p₂ j) * ∑ b₁ : Cell d ν, ∑ b₂ : Cell d ν,
          torLowKac g β γ h (cellToBlock b₂ - cellToBlock b₁) * (a i b₁ * b j b₂) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp_rw [← Finset.mul_sum]
  have hbet_bilin2 (a : W₁.Index → Cell d ν → ℝ) (b : W₂.Index → Cell d ν → ℝ) :
      ∑ i : W₁.Index, ∑ j : W₂.Index, (W₁.p i * W₂.p j) * torBetween (ν := ν) g β γ h (b j) (a i) =
      torBetween (ν := ν) g β γ h (fun c => ∑ j, W₂.p j * b j c) (fun c => ∑ i, W₁.p i * a i c) := by
    rw [Finset.sum_comm, ← hbet_bilin W₂.p W₁.p b a]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hlhs_eq :
      ∑ i : W₁.Index, ∑ j : W₂.Index,
        (W₂.p j * (W₁.p i * (x * (W₁.num i : ℝ) - g.energy (wrapPot g β γ ((ν : ℝ) * h)) (W₁.wave i)) +
            g.T * Real.negMulLog (W₁.p i)) +
        W₁.p i * (W₂.p j * (x * (W₂.num j : ℝ) - g.energy (wrapPot g β γ ((ν : ℝ) * h)) (W₂.wave j)) +
            g.T * Real.negMulLog (W₂.p j)) +
        (W₁.p i * W₂.p j) * ((torBetween (ν := ν) g β γ h (fun c => Tensor.observed (W₁.wave i) (unitCell h c))
              (fun c => Tensor.observed (W₂.wave j) (unitCell h c)) +
            torBetween (ν := ν) g β γ h (fun c => Tensor.observed (W₂.wave j) (unitCell h c))
              (fun c => Tensor.observed (W₁.wave i) (unitCell h c))) / 2)) =
      W₁.payoff (wrapPot g β γ ((ν : ℝ) * h)) x +
        W₂.payoff (wrapPot g β γ ((ν : ℝ) * h)) x +
        (torBetween (ν := ν) g β γ h (W₁.amount h) (W₂.amount h) +
          torBetween (ν := ν) g β γ h (W₂.amount h) (W₁.amount h)) / 2 := by
    simp only [Finset.sum_add_distrib]
    have hA : ∑ i : W₁.Index, ∑ j : W₂.Index, W₂.p j *
          (W₁.p i * (x * (W₁.num i : ℝ) - g.energy (wrapPot g β γ ((ν : ℝ) * h)) (W₁.wave i)) +
            g.T * Real.negMulLog (W₁.p i)) =
        W₁.payoff (wrapPot g β γ ((ν : ℝ) * h)) x := by
      unfold Grand.payoff; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, W₂.trace, one_mul]
    have hB : ∑ i : W₁.Index, ∑ j : W₂.Index, W₁.p i *
          (W₂.p j * (x * (W₂.num j : ℝ) - g.energy (wrapPot g β γ ((ν : ℝ) * h)) (W₂.wave j)) +
            g.T * Real.negMulLog (W₂.p j)) =
        W₂.payoff (wrapPot g β γ ((ν : ℝ) * h)) x := by
      rw [Finset.sum_comm]; unfold Grand.payoff; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, W₁.trace, one_mul]
    have hC : ∑ i : W₁.Index, ∑ j : W₂.Index, (W₁.p i * W₂.p j) *
          ((torBetween (ν := ν) g β γ h (fun c => Tensor.observed (W₁.wave i) (unitCell h c))
              (fun c => Tensor.observed (W₂.wave j) (unitCell h c)) +
            torBetween (ν := ν) g β γ h (fun c => Tensor.observed (W₂.wave j) (unitCell h c))
              (fun c => Tensor.observed (W₁.wave i) (unitCell h c))) / 2) =
        (torBetween (ν := ν) g β γ h (W₁.amount h) (W₂.amount h) +
          torBetween (ν := ν) g β γ h (W₂.amount h) (W₁.amount h)) / 2 := by
      have hr (i : W₁.Index) (j : W₂.Index) :
          (W₁.p i * W₂.p j) *
            ((torBetween (ν := ν) g β γ h (fun c => Tensor.observed (W₁.wave i) (unitCell h c))
                (fun c => Tensor.observed (W₂.wave j) (unitCell h c)) +
              torBetween (ν := ν) g β γ h (fun c => Tensor.observed (W₂.wave j) (unitCell h c))
                (fun c => Tensor.observed (W₁.wave i) (unitCell h c))) / 2) =
          ((W₁.p i * W₂.p j) * torBetween (ν := ν) g β γ h (fun c => Tensor.observed (W₁.wave i) (unitCell h c))
              (fun c => Tensor.observed (W₂.wave j) (unitCell h c)) +
           (W₁.p i * W₂.p j) * torBetween (ν := ν) g β γ h (fun c => Tensor.observed (W₂.wave j) (unitCell h c))
              (fun c => Tensor.observed (W₁.wave i) (unitCell h c))) / 2 := by ring
      simp_rw [hr, ← Finset.sum_div, Finset.sum_add_distrib]
      rw [hbet_bilin W₁.p W₂.p (fun i c => Tensor.observed (W₁.wave i) (unitCell h c))
        (fun j c => Tensor.observed (W₂.wave j) (unitCell h c)), hbet_bilin2]
      rfl
    rw [hA, hB, hC]
  rw [← hlhs_eq]
  change _ ≤ ∑ q : W₁.Index × W₂.Index, _
  rw [Fintype.sum_prod_type]
  exact hsum

/-- Product of `m` `Grand` states on pairwise `Apart` subsets of `cube d (ν * h)`. -/
theorem product_many_wrap [NeZero ν] {ι : Type*} [DecidableEq ι]
    {g : Gas d} {β γ h x : ℝ} {D : ι → Set (Pt d)}
    (hβ : 0 < β) (hγ : 0 < γ) (hh : 1 ≤ h) (hν : 2 * (⌈1 / (γ * h)⌉₊ + 4) < ν)
    (hD : ∀ i j, i ≠ j → Canonical.Apart (D i) (D j) g.r)
    (W : ∀ i, Grand g (D i)) (s : Finset ι) :
    ∃ W_s : Grand g (⋃ i ∈ s, D i),
      (∑ i ∈ s, (W i).payoff (wrapPot g β γ ((ν : ℝ) * h)) x) +
        (∑ i ∈ s, ∑ j ∈ s, if i ≠ j then
          torBetween (ν := ν) g β γ h ((W i).amount h) ((W j).amount h) else 0) / 2 ≤
        W_s.payoff (wrapPot g β γ ((ν : ℝ) * h)) x ∧
      ∀ c : Cell d ν, W_s.amount h c = ∑ i ∈ s, (W i).amount h c := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨(vac g ∅).mono (by simp), ?_, fun c => ?_⟩
    · rw [mono_payoff, vac_payoff]; simp
    · change (vac g ∅).amount h c = 0; exact vac_amount g ∅ h c
  | insert z s hz ih =>
    obtain ⟨W_s, hpay_s, hamt_s⟩ := ih
    have hd : Canonical.Apart (D z) (⋃ i ∈ s, D i) g.r := fun y₁ hy₁ y₂ hy₂ => by
      obtain ⟨i, hi, hy₂'⟩ := mem_iUnion₂.mp hy₂
      exact hD z i (fun h : z = i => hz (h ▸ hi)) y₁ hy₁ y₂ hy₂'
    have hsub : D z ∪ (⋃ i ∈ s, D i) = ⋃ i ∈ insert z s, D i := by simp
    refine ⟨(W z |>.product W_s hd).mono (le_of_eq hsub), ?_, fun c => ?_⟩
    · rw [mono_payoff]
      have hp := product_payoff_wrap (x := x) hβ hγ hh hν (W z) W_s hd
      have hcr : (∑ i ∈ insert z s, ∑ j ∈ insert z s,
            if i ≠ j then torBetween (ν := ν) g β γ h ((W i).amount h) ((W j).amount h) else 0) / 2 =
          (∑ i ∈ s, ∑ j ∈ s,
            if i ≠ j then torBetween (ν := ν) g β γ h ((W i).amount h) ((W j).amount h) else 0) / 2 +
          (torBetween (ν := ν) g β γ h ((W z).amount h) (W_s.amount h) +
            torBetween (ν := ν) g β γ h (W_s.amount h) ((W z).amount h)) / 2 := by
        simp only [Finset.sum_insert hz, ne_eq, not_true_eq_false, ite_false, zero_add, Finset.sum_add_distrib]
        have h1 : ∑ i ∈ s, (if ¬z = i then torBetween (ν := ν) g β γ h ((W z).amount h) ((W i).amount h) else 0) =
            torBetween (ν := ν) g β γ h ((W z).amount h) (W_s.amount h) := by
          refine (Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (fun h : z = i => hz (h ▸ hi))]).trans ?_
          unfold torBetween; simp_rw [hamt_s, Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
        have h2 : ∑ i ∈ s, (if ¬i = z then torBetween (ν := ν) g β γ h ((W i).amount h) ((W z).amount h) else 0) =
            torBetween (ν := ν) g β γ h (W_s.amount h) ((W z).amount h) := by
          refine (Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (fun h : i = z => hz (h ▸ hi))]).trans ?_
          unfold torBetween; simp_rw [hamt_s, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
        rw [h1, h2]; ring
      rw [hcr, Finset.sum_insert hz]
      linarith
    · change ((W z).product W_s hd).amount h c = _
      rw [product_amount, hamt_s, Finset.sum_insert hz]

/-- Push a `Grand` state forward under the piecewise torus shift from `exists_shiftTorus_map`. -/
lemma shiftTorus_grand [NeZero ν] {g : Gas d} {β γ h x : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 < γ) (hh : 0 < h) (hγL : 1 ≤ γ * ((ν : ℝ) * h))
    (B : Finset (Block d ν)) (s : Block d ν)
    (W : Grand g (⋃ σ : Fin d → Bool, deep (region h (S_orth B s σ)) g.r)) :
    let E' := ⋃ σ : Fin d → Bool, translated (deep (region h (S_orth B s σ)) g.r) (shiftVec ν h s σ)
    ∃ W' : Grand g E',
      W.payoff (wrapPot g β γ ((ν : ℝ) * h)) x ≤ W'.payoff (wrapPot g β γ ((ν : ℝ) * h)) x ∧
      ∀ b : Block d ν, W'.amount h (blockToCell (b + s)) = W.amount h (blockToCell b) := by
  intro E'
  choose T hnorm hoverlap hkin_le hpair_eq hcount_eq using fun k : ℕ =>
    exists_shiftTorus_map (g := g) hβ hγ hh hγL B s k
  let W' : Grand g E' :=
    { Index := W.Index
      finite := W.finite
      num := W.num
      wave := fun i => T (W.num i) (W.wave i)
      p := W.p
      unit := fun i => hnorm (W.num i) (W.wave i) (W.unit i)
      orth := fun i j hne heq => by
        rw [eqRec_apply_sector heq T (W.wave j),
          hoverlap (W.num i) (W.wave i) (heq ▸ W.wave j) (W.unit i) ((eqRec_normalized_symm heq _).mpr (W.unit j))]
        exact W.orth i j hne heq
      nonneg := W.nonneg
      trace := W.trace }
  refine ⟨W', ?_, fun b => ?_⟩
  · unfold Grand.payoff Gas.energy
    refine Finset.sum_le_sum fun i _ => ?_
    have hk := hkin_le (W.num i) (W.wave i) (W.unit i)
    have hp := hpair_eq (W.num i) (W.wave i) (W.unit i)
    have h1 := mul_le_mul_of_nonneg_left hk g.kinetic_pos.le
    have h2 : x * (W.num i : ℝ) - (g.K * (W.wave i).kinetic + (W.wave i).pair (wrapPot g β γ ((ν : ℝ) * h))) ≤
        x * (W.num i : ℝ) - (g.K * (T (W.num i) (W.wave i)).kinetic +
          (T (W.num i) (W.wave i)).pair (wrapPot g β γ ((ν : ℝ) * h))) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (W.nonneg i)
    dsimp only [W']; linarith
  · unfold Grand.amount
    exact Finset.sum_congr rfl fun i _ => congrArg (W.p i * ·) (hcount_eq (W.num i) (W.wave i) (W.unit i) b)

end Grand

/-! ## Step 5: Directed-limit gluing bound for `m` `CorridorReduction`s (Proposition 5.2) -/

/-- Turn a finite truncation `F` (with positive total mass `q`) of `kept` into a normalized `Grand g E`. -/
def keptTruncGrand [NeZero ν] {g : Gas d} {E : Set (Pt d)} {v : Pt d → ℝ} {h : ℝ} {n : ℕ}
    (kept : ∀ k : Fin (n + 1), CorridorBlock g E v h ν k.val)
    (F : ∀ k : Fin (n + 1), Finset (kept k).Index)
    (hq : 0 < ∑ k, ∑ r ∈ F k, (kept k).p r) : Grand g E where
  Index := Σ k : Fin (n + 1), ↥(F k)
  num idx := idx.1.val
  wave idx := (kept idx.1).vec idx.2.val
  p idx := (kept idx.1).p idx.2.val / (∑ k, ∑ r ∈ F k, (kept k).p r)
  unit idx := (kept idx.1).unit idx.2.val
  orth idx₁ idx₂ hne heq := by
    cases idx₁ with | mk k₁ r₁ => cases idx₂ with | mk k₂ r₂ =>
      have hk : k₁ = k₂ := Fin.ext heq
      subst hk
      have hr : r₁.val ≠ r₂.val := fun h' => hne (Sigma.ext rfl (heq_of_eq (Subtype.ext h')))
      exact (kept k₁).orth r₁.val r₂.val hr
  nonneg idx := div_nonneg ((kept idx.1).pos idx.2.val).le hq.le
  trace := by
    rw [Fintype.sum_sigma]
    simp_rw [← Finset.sum_div]
    have h1 : ∑ k : Fin (n + 1), ∑ r : ↥(F k), (kept k).p r.val = ∑ k, ∑ r ∈ F k, (kept k).p r :=
      Finset.sum_congr rfl fun k _ => Finset.sum_coe_sort (F k) (kept k).p
    rw [h1, div_self hq.ne']

lemma keptTruncGrand_payoff [NeZero ν] {g : Gas d} {E : Set (Pt d)} {v : Pt d → ℝ} {h x : ℝ} {n : ℕ}
    (kept : ∀ k : Fin (n + 1), CorridorBlock g E v h ν k.val)
    (F : ∀ k : Fin (n + 1), Finset (kept k).Index)
    (hq : 0 < ∑ k, ∑ r ∈ F k, (kept k).p r) :
    let q := ∑ k, ∑ r ∈ F k, (kept k).p r
    q * (keptTruncGrand kept F hq).payoff v x + g.T * Real.negMulLog q =
      ∑ k : Fin (n + 1), ∑ r ∈ F k,
        ((kept k).p r * (x * (k.val : ℝ) - g.energy v ((kept k).vec r)) +
          g.T * Real.negMulLog ((kept k).p r)) := by
  intro q
  let W := keptTruncGrand kept F hq
  have h1 : q * W.payoff v x + g.T * Real.negMulLog q =
      ∑ idx : W.Index, (q * (W.p idx * (x * (W.num idx : ℝ) - g.energy v (W.wave idx)) +
        g.T * Real.negMulLog (W.p idx)) + W.p idx * (g.T * Real.negMulLog q)) := by
    conv_lhs => rhs; rw [← one_mul (g.T * Real.negMulLog q), ← W.trace]
    unfold Grand.payoff
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [h1]
  change ∑ idx : Σ k : Fin (n + 1), ↥(F k), _ = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_coe_sort (F k)]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hp : (kept k).p r.val = q * W.p ⟨k, r⟩ := (mul_div_cancel₀ _ hq.ne').symm
  change q * (W.p ⟨k, r⟩ * (x * (k.val : ℝ) - g.energy v ((kept k).vec r.val)) +
      g.T * Real.negMulLog (W.p ⟨k, r⟩)) + W.p ⟨k, r⟩ * (g.T * Real.negMulLog q) =
    (kept k).p r.val * (x * (k.val : ℝ) - g.energy v ((kept k).vec r.val)) +
      g.T * Real.negMulLog ((kept k).p r.val)
  rw [hp, Real.negMulLog_mul]
  ring

lemma keptTruncGrand_amount [NeZero ν] {g : Gas d} {E : Set (Pt d)} {v : Pt d → ℝ} {h : ℝ} {n : ℕ}
    (kept : ∀ k : Fin (n + 1), CorridorBlock g E v h ν k.val)
    (F : ∀ k : Fin (n + 1), Finset (kept k).Index)
    (hq : 0 < ∑ k, ∑ r ∈ F k, (kept k).p r) (c : Cell d ν) :
    (keptTruncGrand kept F hq).amount h c =
      (∑ k, ∑ r ∈ F k, (kept k).p r)⁻¹ *
        ∑ k, ∑ r ∈ F k, (kept k).p r * Tensor.observed ((kept k).vec r) (unitCell h c) := by
  unfold Grand.amount keptTruncGrand
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_coe_sort (F k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring

private lemma tendsto_fintype_sum {α ι : Type*} [Fintype ι] {l : Filter α}
    (f : ι → α → ℝ) (a : ι → ℝ) (hfa : ∀ i, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i : ι, f i x) l (𝓝 (∑ i : ι, a i)) := by
  classical
  have h : ∀ s : Finset ι, Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hfa i).add ih
  exact h Finset.univ

set_option maxHeartbeats 600000 in
/-- Directed limit of `Grand.product_many_wrap` over `m` `CorridorReduction`s! -/
lemma corridor_grand_limit [NeZero ν] {g : Gas d} (hT : 0 < g.T) {β γ h x : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hh : 1 ≤ h) (hγL : 1 ≤ γ * ((ν : ℝ) * h))
    (hν : 2 * (⌈1 / (γ * h)⌉₊ + 4) < ν)
    (hBdd : BddAbove (payoffs g (wrapPot g β γ ((ν : ℝ) * h)) x ((ν : ℝ) * h)))
    (m : ℕ) (sh : Fin m → Block d ν) (B : Fin m → Finset (Block d ν))
    (hB_disj : ∀ j₁ j₂, j₁ ≠ j₂ →
      Disjoint ((B j₁).image (· + sh j₁)) ((B j₂).image (· + sh j₂)))
    (S_val : Fin m → ℝ) (S_corr : Fin m → ℝ)
    (kept : ∀ j : Fin m, ∀ k : Fin (n + 1),
      CorridorBlock g (⋃ σ : Fin d → Bool, deep (region h (S_orth (B j) (sh j) σ)) g.r)
        (wrapPot g β γ ((ν : ℝ) * h)) h ν k.val)
    (hmass1 : ∀ j : Fin m, ∑ k, (kept j k).mass = 1)
    (hsubadd : ∀ j : Fin m, ∀ s < S_val j,
      ∃ F : ∀ k, Finset (kept j k).Index,
        s ≤ S_corr j + ∑ k, ∑ r ∈ F k, Real.negMulLog ((kept j k).p r)) :
    (∑ j : Fin m, (x * (∑ k, (kept j k).mass * (k.val : ℝ)) -
        (∑ k, (kept j k).energy) + g.T * (S_val j - S_corr j))) +
      torBonus g β γ h (fun j c => ∑ k, (kept j k).cell (blockToCell (cellToBlock c - sh j))) / 2 ≤
    wrapTot g β γ x ((ν : ℝ) * h) := by
  classical
  have hr0 : 0 ≤ g.r := zero_le_one.trans g.short.one_le
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  let D_orth (j : Fin m) (σ : Fin d → Bool) : Set (Pt d) := region h (S_orth (B j) (sh j) σ)
  let E' (j : Fin m) : Set (Pt d) :=
    ⋃ σ : Fin d → Bool, translated (deep (D_orth j σ) g.r) (shiftVec ν h (sh j) σ)
  -- E' j ⊆ cube d (ν * h) and pairwise Apart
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
  -- For any ε > 0, prove LHS - m * g.T * ε ≤ wrapTot by taking a directed limit over F!
  suffices hε : ∀ ε > 0,
      (∑ j : Fin m, (x * (∑ k, (kept j k).mass * (k.val : ℝ)) -
          (∑ k, (kept j k).energy) + g.T * (S_val j - ε - S_corr j))) +
        torBonus g β γ h (fun j c => ∑ k, (kept j k).cell (blockToCell (cellToBlock c - sh j))) / 2 ≤
      wrapTot g β γ x ((ν : ℝ) * h) by
    by_contra! hgt
    let gap := ((∑ j : Fin m, (x * (∑ k, (kept j k).mass * (k.val : ℝ)) -
          (∑ k, (kept j k).energy) + g.T * (S_val j - S_corr j))) +
        torBonus g β γ h (fun j c => ∑ k, (kept j k).cell (blockToCell (cellToBlock c - sh j))) / 2) -
        wrapTot g β γ x ((ν : ℝ) * h)
    have hgap : 0 < gap := sub_pos.mpr hgt
    let ε := gap / (2 * ((m : ℝ) + 1) * g.T)
    have hεp : 0 < ε := div_pos hgap (by positivity)
    have h1 := hε ε hεp
    have hrew : ∑ j : Fin m, (x * (∑ k, (kept j k).mass * (k.val : ℝ)) -
          (∑ k, (kept j k).energy) + g.T * (S_val j - ε - S_corr j)) =
        (∑ j : Fin m, (x * (∑ k, (kept j k).mass * (k.val : ℝ)) -
          (∑ k, (kept j k).energy) + g.T * (S_val j - S_corr j))) - (m : ℝ) * g.T * ε := by
      have hsub : ∀ j : Fin m,
          x * (∑ k, (kept j k).mass * (k.val : ℝ)) - (∑ k, (kept j k).energy) + g.T * (S_val j - ε - S_corr j) =
          (x * (∑ k, (kept j k).mass * (k.val : ℝ)) - (∑ k, (kept j k).energy) + g.T * (S_val j - S_corr j)) - g.T * ε :=
        fun j => by ring
      simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hrew] at h1
    have hsmall : (m : ℝ) * g.T * ε ≤ gap / 2 := by
      unfold ε
      have hden : 0 < 2 * ((m : ℝ) + 1) * g.T := by positivity
      have hm_le : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
      calc (m : ℝ) * g.T * (gap / (2 * ((m : ℝ) + 1) * g.T))
          = gap * ((m : ℝ) / (2 * ((m : ℝ) + 1))) := by field_simp [hT.ne', hden.ne']
        _ ≤ gap * (1 / 2) := mul_le_mul_of_nonneg_left (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith) hgap.le
        _ = gap / 2 := by ring
    unfold gap at hsmall
    linarith
  intro ε hεp
  choose F0 hF0 using fun j : Fin m => hsubadd j (S_val j - ε) (by linarith)
  -- Product directed type of finite truncations across all (j, k)
  let Trunc := ∀ (j : Fin m) (k : Fin (n + 1)), Finset (kept j k).Index
  let q_fn (F : Trunc) (j : Fin m) : ℝ := ∑ k, ∑ r ∈ F j k, (kept j k).p r
  let num_fn (F : Trunc) (j : Fin m) : ℝ := ∑ k, (∑ r ∈ F j k, (kept j k).p r) * (k.val : ℝ)
  let ene_fn (F : Trunc) (j : Fin m) : ℝ := ∑ k, ∑ r ∈ F j k, (kept j k).p r * g.energy (wrapPot g β γ ((ν : ℝ) * h)) ((kept j k).vec r)
  let cell_fn (F : Trunc) (j : Fin m) (c : Cell d ν) : ℝ :=
    (q_fn F j)⁻¹ * ∑ k, ∑ r ∈ F j k, (kept j k).p r * Tensor.observed ((kept j k).vec r) (unitCell h (blockToCell (cellToBlock c - sh j)))
  -- Each coordinate converges along atTop on Trunc!
  have hproj (j : Fin m) (k : Fin (n + 1)) :
      Tendsto (fun F : Trunc => F j k) atTop atTop :=
    Filter.tendsto_atTop.mpr fun s =>
      Filter.eventually_atTop.mpr ⟨fun j' k' => if hj : j' = j then (if hk : k' = k then hj ▸ hk ▸ s else ∅) else ∅,
        fun F hF => by have := hF j k; simpa using this⟩
  have hq_lim (j : Fin m) : Tendsto (fun F : Trunc => q_fn F j) atTop (𝓝 1) := by
    rw [← hmass1 j]
    exact tendsto_fintype_sum (fun (k : Fin (n + 1)) (F : Trunc) => ∑ r ∈ F j k, (kept j k).p r)
      (fun k => (kept j k).mass)
      fun k => ((kept j k).trace).comp (hproj j k)
  have hnum_lim (j : Fin m) : Tendsto (fun F : Trunc => num_fn F j) atTop (𝓝 (∑ k, (kept j k).mass * (k.val : ℝ))) :=
    tendsto_fintype_sum (fun (k : Fin (n + 1)) (F : Trunc) => (∑ r ∈ F j k, (kept j k).p r) * (k.val : ℝ))
      (fun k => (kept j k).mass * (k.val : ℝ))
      fun k => (((kept j k).trace).comp (hproj j k)).mul_const (k.val : ℝ)
  have hene_lim (j : Fin m) : Tendsto (fun F : Trunc => ene_fn F j) atTop (𝓝 (∑ k, (kept j k).energy)) :=
    tendsto_fintype_sum
      (fun (k : Fin (n + 1)) (F : Trunc) => ∑ r ∈ F j k, (kept j k).p r * g.energy (wrapPot g β γ ((ν : ℝ) * h)) ((kept j k).vec r))
      (fun k => (kept j k).energy)
      fun k => ((kept j k).form).comp (hproj j k)
  have hcell_lim (j : Fin m) (c : Cell d ν) :
      Tendsto (fun F : Trunc => cell_fn F j c) atTop
        (𝓝 (∑ k, (kept j k).cell (blockToCell (cellToBlock c - sh j)))) := by
    have h1 := ((hq_lim j).inv₀ one_ne_zero).mul
      (tendsto_fintype_sum
        (fun (k : Fin (n + 1)) (F : Trunc) => ∑ r ∈ F j k, (kept j k).p r * Tensor.observed ((kept j k).vec r) (unitCell h (blockToCell (cellToBlock c - sh j))))
        (fun k => (kept j k).cell (blockToCell (cellToBlock c - sh j)))
        fun k => ((kept j k).cells (blockToCell (cellToBlock c - sh j))).comp (hproj j k))
    simpa [cell_fn] using h1
  have hneg_lim (j : Fin m) : Tendsto (fun F : Trunc => g.T * Real.negMulLog (q_fn F j)) atTop (𝓝 0) := by
    have h1 := (Real.continuous_negMulLog.continuousAt.tendsto.comp (hq_lim j)).const_mul g.T
    simpa [Real.negMulLog_one] using h1
  have hbon_lim :
      Tendsto (fun F : Trunc => torBonus g β γ h (cell_fn F) / 2) atTop
        (𝓝 (torBonus g β γ h (fun j c => ∑ k, (kept j k).cell (blockToCell (cellToBlock c - sh j))) / 2)) := by
    unfold torBonus torBetween
    refine (tendsto_fintype_sum
      (fun (j₁ : Fin m) (F : Trunc) => ∑ j₂, if j₁ ≠ j₂ then ∑ c₁, ∑ c₂, torLowKac g β γ h (cellToBlock c₂ - cellToBlock c₁) * (cell_fn F j₁ c₁ * cell_fn F j₂ c₂) else 0)
      (fun j₁ => ∑ j₂, if j₁ ≠ j₂ then ∑ c₁, ∑ c₂, torLowKac g β γ h (cellToBlock c₂ - cellToBlock c₁) * ((∑ k, (kept j₁ k).cell (blockToCell (cellToBlock c₁ - sh j₁))) * (∑ k, (kept j₂ k).cell (blockToCell (cellToBlock c₂ - sh j₂)))) else 0)
      fun j₁ => tendsto_fintype_sum
        (fun (j₂ : Fin m) (F : Trunc) => if j₁ ≠ j₂ then ∑ c₁, ∑ c₂, torLowKac g β γ h (cellToBlock c₂ - cellToBlock c₁) * (cell_fn F j₁ c₁ * cell_fn F j₂ c₂) else 0)
        (fun j₂ => if j₁ ≠ j₂ then ∑ c₁, ∑ c₂, torLowKac g β γ h (cellToBlock c₂ - cellToBlock c₁) * ((∑ k, (kept j₁ k).cell (blockToCell (cellToBlock c₁ - sh j₁))) * (∑ k, (kept j₂ k).cell (blockToCell (cellToBlock c₂ - sh j₂)))) else 0)
        fun j₂ => ?_).div_const 2
    by_cases hne : j₁ ≠ j₂
    · simp_rw [ite_eq_left hne]
      exact tendsto_fintype_sum
        (fun (c₁ : Cell d ν) (F : Trunc) => ∑ c₂, torLowKac g β γ h (cellToBlock c₂ - cellToBlock c₁) * (cell_fn F j₁ c₁ * cell_fn F j₂ c₂))
        (fun c₁ => ∑ c₂, torLowKac g β γ h (cellToBlock c₂ - cellToBlock c₁) * ((∑ k, (kept j₁ k).cell (blockToCell (cellToBlock c₁ - sh j₁))) * (∑ k, (kept j₂ k).cell (blockToCell (cellToBlock c₂ - sh j₂)))))
        fun c₁ => tendsto_fintype_sum
          (fun (c₂ : Cell d ν) (F : Trunc) => torLowKac g β γ h (cellToBlock c₂ - cellToBlock c₁) * (cell_fn F j₁ c₁ * cell_fn F j₂ c₂))
          (fun c₂ => torLowKac g β γ h (cellToBlock c₂ - cellToBlock c₁) * ((∑ k, (kept j₁ k).cell (blockToCell (cellToBlock c₁ - sh j₁))) * (∑ k, (kept j₂ k).cell (blockToCell (cellToBlock c₂ - sh j₂)))))
          fun c₂ => ((hcell_lim j₁ c₁).mul (hcell_lim j₂ c₂)).const_mul _
    · simp_rw [ite_eq_right hne]; exact tendsto_const_nhds
  -- Limit of the LHS of the finite-truncation inequality!
  let lhs_fn (F : Trunc) : ℝ :=
    (∑ j : Fin m, ((q_fn F j)⁻¹ * (x * num_fn F j - ene_fn F j +
      g.T * (S_val j - ε - S_corr j) - g.T * Real.negMulLog (q_fn F j)))) +
    torBonus g β γ h (cell_fn F) / 2
  have hlhs_lim : Tendsto lhs_fn atTop
      (𝓝 ((∑ j : Fin m, (x * (∑ k, (kept j k).mass * (k.val : ℝ)) -
          (∑ k, (kept j k).energy) + g.T * (S_val j - ε - S_corr j))) +
        torBonus g β γ h (fun j c => ∑ k, (kept j k).cell (blockToCell (cellToBlock c - sh j))) / 2)) := by
    refine (tendsto_fintype_sum
      (fun (j : Fin m) (F : Trunc) => (q_fn F j)⁻¹ * (x * num_fn F j - ene_fn F j + g.T * (S_val j - ε - S_corr j) - g.T * Real.negMulLog (q_fn F j)))
      (fun j => x * (∑ k, (kept j k).mass * (k.val : ℝ)) - (∑ k, (kept j k).energy) + g.T * (S_val j - ε - S_corr j))
      fun j => ?_).add hbon_lim
    have hterm := ((hq_lim j).inv₀ one_ne_zero).mul
      (((((hnum_lim j).const_mul x).sub (hene_lim j)).add
        (tendsto_const_nhds (x := g.T * (S_val j - ε - S_corr j)))).sub (hneg_lim j))
    simpa only [inv_one, one_mul, sub_zero] using hterm
  refine le_of_tendsto hlhs_lim ?_
  have hev_pos : ∀ᶠ F : Trunc in atTop, ∀ j : Fin m, 0 < q_fn F j :=
    Filter.eventually_all.mpr fun j => (hq_lim j).eventually (Ioi_mem_nhds zero_lt_one)
  have hev_ge : ∀ᶠ F : Trunc in atTop, ∀ j : Fin m, ∀ k : Fin (n + 1), F0 j k ⊆ F j k :=
    Filter.eventually_atTop.mpr ⟨F0, fun F hF j k => hF j k⟩
  filter_upwards [hev_pos, hev_ge] with F hFq hFge
  -- Build shifted Grand states W' j for each j : Fin m and apply Grand.product_many_wrap!
  choose W' hW'_pay hW'_amt using fun j : Fin m =>
    Grand.shiftTorus_grand (g := g) (x := x) hβ.le hγ hh0 hγL (B j) (sh j)
      (keptTruncGrand (kept j) (F j) (hFq j))
  obtain ⟨W_all, hW_all_pay, _⟩ :=
    Grand.product_many_wrap hβ hγ hh hν hE'_apart W' Finset.univ
  have hW_all_le : W_all.payoff (wrapPot g β γ ((ν : ℝ) * h)) x ≤ wrapTot g β γ x ((ν : ℝ) * h) :=
    (W_all.mono (iUnion₂_subset fun j _ => hE'_cube j)).payoff_le hBdd
  -- Compare W' j.amount h c = cell_fn F j c
  have hamt_eq (j : Fin m) (c : Cell d ν) : (W' j).amount h c = cell_fn F j c := by
    have h1 := hW'_amt j (cellToBlock c - sh j)
    rw [sub_add_cancel, blockToCell_right_inv] at h1
    rw [h1, keptTruncGrand_amount]
  have hbon_eq : (∑ j₁ : Fin m, ∑ j₂ : Fin m,
      if j₁ ≠ j₂ then torBetween (ν := ν) g β γ h ((W' j₁).amount h) ((W' j₂).amount h) else 0) / 2 =
      torBonus (ν := ν) g β γ h (cell_fn F) / 2 := by
    unfold torBonus; congr 1
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    split_ifs with hne
    · congr 1 <;> funext c <;> exact hamt_eq _ c
    · rfl
  -- Compare each term of lhs_fn F with (W' j).payoff
  have hj_le (j : Fin m) :
      (q_fn F j)⁻¹ * (x * num_fn F j - ene_fn F j +
        g.T * (S_val j - ε - S_corr j) - g.T * Real.negMulLog (q_fn F j)) ≤
      (W' j).payoff (wrapPot g β γ ((ν : ℝ) * h)) x := by
    have hqp : 0 < q_fn F j := hFq j
    rw [inv_mul_le_iff₀ hqp]
    have hkp := keptTruncGrand_payoff (x := x) (kept j) (F j) hqp
    have hent_mono : S_val j - ε - S_corr j ≤ ∑ k, ∑ r ∈ F j k, Real.negMulLog ((kept j k).p r) := by
      have h1 : S_val j - ε - S_corr j ≤ ∑ k, ∑ r ∈ F0 j k, Real.negMulLog ((kept j k).p r) := by
        linarith [hF0 j]
      refine h1.trans (Finset.sum_le_sum fun k _ => Finset.sum_le_sum_of_subset_of_nonneg (hFge j k)
        fun r _ _ => Real.negMulLog_nonneg ((kept j k).pos r).le ((kept j k).le_one r))
    have hsum_eq : ∑ k : Fin (n + 1), ∑ r ∈ F j k,
        ((kept j k).p r * (x * (k.val : ℝ) - g.energy (wrapPot g β γ ((ν : ℝ) * h)) ((kept j k).vec r)) +
          g.T * Real.negMulLog ((kept j k).p r)) =
        x * num_fn F j - ene_fn F j + g.T * ∑ k, ∑ r ∈ F j k, Real.negMulLog ((kept j k).p r) := by
      simp only [Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1; congr 1
      unfold num_fn; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    have hmul_pay := mul_le_mul_of_nonneg_left (hW'_pay j) hqp.le
    have hT_ent := mul_le_mul_of_nonneg_left hent_mono hT.le
    linarith [hkp, hsum_eq, hmul_pay, hT_ent]
  have hsum_j := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj_le j
  unfold lhs_fn
  linarith [hsum_j, hbon_eq, hW_all_pay, hW_all_le]

/-! ## Step 6: Main positive-temperature theorem `torMeasuredSystem_thermal` -/

set_option maxHeartbeats 1200000 in
/-- Construction of `TorMeasuredSystem` for positive temperature (`0 < g.T`) from ONLY
`Published.ThermalLimit` and the minimal Section 2.1 `Published.FockSSA` primitives,
with the explicit `2 * (⌈1 / (γ * h)⌉₊ + 4) < ν` guard. -/
theorem torMeasuredSystem_thermal (g : Gas d) (hT : 0 < g.T)
    (lim : Published.ThermalLimit g) (fock : Published.FockSSA g)
    {M_bnd : ℝ} (hM : 0 < M_bnd) :
    ∃ C_cor > 0,
      ∀ (β x : ℝ), 0 < β → β ≤ M_bnd → |x| ≤ M_bnd →
      ∀ (γ h : ℝ), 0 < γ → g.r + 5 ≤ h → γ * h ≤ 1 →
      ∀ (ν : ℕ) [NeZero ν], 2 * (⌈1 / (γ * h)⌉₊ + 4) < ν →
      ∀ (n : ℕ) (u : Canonical g (cube d ((ν : ℝ) * h)) n)
        (Z : Type) [Fintype Z] [DecidableEq Z]
        (Q : Z → Position d n → ℝ) (D : ℝ) (hD : 0 ≤ D) (hQ : ∀ z, Outcome (Q z) D),
        (∀ y, ∑ z, Q z y = 1) →
        (∀ z (π : Equiv.Perm (Fin n)) y, Q z (y ∘ π) = Q z y) →
        Nonempty (TorMeasuredSystem g β γ h x D u Q hD hQ C_cor) := by
  classical
  obtain ⟨B_p, hB⟩ := profile_bound
  obtain ⟨C_svs, hCsvs, hfock⟩ := fock hT
  have hr0 : 0 ≤ g.r := zero_le_one.trans g.short.one_le
  have hBφ_nn : 0 ≤ siteBound d g.short.finiteRange.choose g.r := siteBound_nonneg d _ g.r
  have hBJ_nn : 0 ≤ g.long.bounded.choose := (g.long.nonneg 0).trans (g.long.bounded.choose_spec 0)
  have hsc_ge1 : 1 ≤ Canonical.scale d := by unfold Canonical.scale; linarith [show (0 : ℝ) ≤ ((d : ℝ) + 3) ^ d by positivity]
  let C_single_T : ℝ :=
    (siteBound d g.short.finiteRange.choose g.r + g.K * slopeCost d B_p + 1) * cellPrice d g.r +
    C_svs * cellCoverPrice d g.r +
    g.T * (Real.log (Canonical.scale d) + (d : ℝ))
  let C_row : ℝ := siteBound d g.short.finiteRange.choose g.r +
    M_bnd * (3 : ℝ) ^ d * g.long.bounded.choose * (2 * (d : ℝ) + 4) ^ d
  let C_step_T : ℝ :=
    (M_bnd + C_row + g.K * slopeCost d B_p + M_bnd * ((d : ℝ) + 3) ^ d) * cellPrice d g.r +
    C_svs * cellCoverPrice d g.r
  let C_cor : ℝ := max (C_single_T + 1) ((4 * (d : ℝ) + 1) * C_step_T + 1)
  have hCcor_pos : 0 < C_cor := by
    have h1 : 0 ≤ C_single_T := by
      unfold C_single_T cellPrice facePrice cellCoverPrice faceCoverPrice slopeCost
      have := g.kinetic_pos
      have := Real.log_nonneg hsc_ge1
      positivity
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨C_cor, hCcor_pos, ?_⟩
  intro β x hβ hβM hxM γ h hγ hh hγh1 ν _ hν n u Z _ _ Q D hD hQ hQsum hQsym
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := zero_lt_one.trans_le hh1
  have hγ1 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le hh1).trans hγh1
  have hL_pos : 0 < (ν : ℝ) * h := mul_pos (Nat.cast_pos.mpr (NeZero.pos ν)) hh0
  have hγL : 1 ≤ γ * ((ν : ℝ) * h) := by
    have h1 : 1 / (γ * h) ≤ (ν : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈1 / (γ * h)⌉₊ ≤ ν by omega))
    have h2 := (div_le_iff₀ (mul_pos hγ hh0)).mp h1
    linarith
  have hv_short := wrapPot_short g hβ.le hγ hL_pos
  have hBdd_wrap : BddAbove (payoffs g (wrapPot g β γ ((ν : ℝ) * h)) x ((ν : ℝ) * h)) :=
    (lim hT _ _ hv_short).1 x ((ν : ℝ) * h) hL_pos
  have hrow_wrap : RowBound (wrapPot g β γ ((ν : ℝ) * h)) C_row := by
    intro N y hy i s hi
    refine (wrapPot_rowBound g hβ.le hγ hγ1 N y hy i s hi).trans ?_
    unfold C_row
    have : 0 ≤ (3 : ℝ) ^ d * g.long.bounded.choose * (2 * (d : ℝ) + 4) ^ d := by positivity
    nlinarith
  have hCrow_nn : 0 ≤ C_row := by unfold C_row; positivity
  -- 1. Build explicit measured Canonical states st z hz + Prop 4.2(a) via Gram diagonalization!
  obtain ⟨st, hst_val, hst_grad, hst_ent⟩ := exists_measured_canonical u Q hD hQ hQsum hQsym
  -- Helper: link expectations of st z hz to measMean and measKin
  have hst_mean (z : Z) (hz : 0 < measProb u Q z) (f : Position d n → ℝ)
      (hint_st : ∀ r σ, Integrable fun y => f y * ‖((st z hz).wave r).val σ y‖ ^ 2)
      (hint_u : ∀ i σ, Integrable fun y => (Q z y * f y) * ‖(u.wave i).val σ y‖ ^ 2) :
      ∑ r, (st z hz).p r * Slice.meanPotential ((st z hz).wave r) f = measMean u Q z f := by
    unfold Slice.meanPotential measMean
    have hσ (σ : Fin (g.spin ^ n)) :
        ∑ r, (st z hz).p r * ∫ y, f y * ‖((st z hz).wave r).val σ y‖ ^ 2 =
        (measProb u Q z)⁻¹ * ∑ i, u.p i * ∫ y, (Q z y * f y) * ‖(u.wave i).val σ y‖ ^ 2 := by
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ fun r _ => (hint_st r σ).const_mul _,
        ← integral_finsetSum _ fun i _ => (hint_u i σ).const_mul _, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hst_val z hz σ] with y hy
      calc ∑ r, (st z hz).p r * (f y * ‖((st z hz).wave r).val σ y‖ ^ 2)
          = f y * ∑ r, (st z hz).p r * ‖((st z hz).wave r).val σ y‖ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
        _ = f y * ((measProb u Q z)⁻¹ * ∑ i, u.p i * (Q z y * ‖(u.wave i).val σ y‖ ^ 2)) := by rw [hy]
        _ = (measProb u Q z)⁻¹ * ∑ i, u.p i * ((Q z y * f y) * ‖(u.wave i).val σ y‖ ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
    calc ∑ r, (st z hz).p r * ∑ σ, ∫ y, f y * ‖((st z hz).wave r).val σ y‖ ^ 2
        = ∑ σ, ∑ r, (st z hz).p r * ∫ y, f y * ‖((st z hz).wave r).val σ y‖ ^ 2 := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ σ, (measProb u Q z)⁻¹ * ∑ i, u.p i * ∫ y, (Q z y * f y) * ‖(u.wave i).val σ y‖ ^ 2 :=
          Finset.sum_congr rfl fun σ _ => hσ σ
      _ = (measProb u Q z)⁻¹ * ∑ i, u.p i * ∑ σ, ∫ y, (Q z y * f y) * ‖(u.wave i).val σ y‖ ^ 2 := by
          rw [← Finset.mul_sum]; congr 1
          symm; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  have hst_kin (z : Z) (hz : 0 < measProb u Q z) (b : Block d ν) :
      ∑ r, (st z hz).p r * blockKin g h ((st z hz).wave r) b = measKin u hD hQ z b := by
    unfold blockKin measKin
    have hσja (σ) (j : Fin n) (a : Fin d) :
        ∑ r, (st z hz).p r * ∫ y in {y : Position d n | y j ∈ box h (torLift b)},
          ‖((st z hz).wave r).grad σ j a y‖ ^ 2 =
        (measProb u Q z)⁻¹ * ∑ i, u.p i * ∫ y in {y : Position d n | y j ∈ box h (torLift b)},
          ‖(Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD)).grad σ j a y‖ ^ 2 := by
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ fun r _ => ((((st z hz).wave r).gradSquare σ j a).norm.integrable_sq.integrableOn).const_mul _,
        ← integral_finsetSum _ fun i _ => (((Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD)).gradSquare σ j a).norm.integrable_sq.integrableOn).const_mul _,
        ← integral_const_mul]
      refine setIntegral_congr_ae ((measurable_box h (torLift b)).preimage (measurable_pi_apply j)) ?_
      filter_upwards [hst_grad z hz σ j a] with y hy _
      exact hy
    calc ∑ r, (st z hz).p r * (g.K * ∑ σ, ∑ j, ∑ a, ∫ y in {y | y j ∈ box h (torLift b)}, ‖((st z hz).wave r).grad σ j a y‖ ^ 2)
        = g.K * ∑ σ, ∑ j, ∑ a, ∑ r, (st z hz).p r * ∫ y in {y | y j ∈ box h (torLift b)}, ‖((st z hz).wave r).grad σ j a y‖ ^ 2 := by
          simp_rw [← mul_assoc, mul_comm _ g.K, mul_assoc, ← Finset.mul_sum]
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
      _ = g.K * ∑ σ, ∑ j, ∑ a, (measProb u Q z)⁻¹ * ∑ i, u.p i * ∫ y in {y | y j ∈ box h (torLift b)},
            ‖(Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD)).grad σ j a y‖ ^ 2 := by simp_rw [hσja]
      _ = (measProb u Q z)⁻¹ * ∑ i, u.p i * (g.K * ∑ σ, ∑ j, ∑ a, ∫ y in {y | y j ∈ box h (torLift b)},
            ‖(Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD)).grad σ j a y‖ ^ 2) := by
          symm
          simp_rw [← mul_assoc, mul_comm _ g.K, mul_assoc]
          have hpull : (measProb u Q z)⁻¹ * ∑ i, g.K * (u.p i * ∑ σ, ∑ j, ∑ a, ∫ y in {y | y j ∈ box h (torLift b)},
              ‖(Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD)).grad σ j a y‖ ^ 2) =
              g.K * ∑ σ, ∑ j, ∑ a, (measProb u Q z)⁻¹ * ∑ i, u.p i * ∫ y in {y | y j ∈ box h (torLift b)},
              ‖(Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD)).grad σ j a y‖ ^ 2 := by
            rw [← Finset.mul_sum, ← mul_assoc, mul_comm (measProb u Q z)⁻¹ g.K, mul_assoc]; congr 1
            simp_rw [← Finset.mul_sum]; congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
          convert hpull using 2
  -- Helper: integrability of links v h b c on normalized waves and Q-weighted waves
  have hQ_bm (z : Z) : BM (Q z) := ⟨((hQ z).smooth).continuous.measurable, 1, fun y => by
    rw [abs_of_nonneg ((hQ z).nonneg y)]
    calc Q z y ≤ ∑ z', Q z' y := Finset.single_le_sum (fun z' _ => (hQ z').nonneg y) (Finset.mem_univ z)
      _ = 1 := hQsum y⟩
  have hlinks_int {v : Pt d → ℝ} {R : ℝ} (hv : IsShortForce v R) (b c : Block d ν)
      (ψ : Sector g n) (hψ : g.normalized (cube d ((ν : ℝ) * h)) ψ) (σ) :
      Integrable fun y => links v h (torLift b) (torLift c) y * ‖ψ.val σ y‖ ^ 2 :=
    links_int hv (fun σ' => (hψ.2.1 σ').mono fun _ hy hne => (hy hne).1) h (torLift b) (torLift c) σ
  -- 2. Invoke Published.FockSSA on each st z hz!
  choose S_pos hS_empty hS_nn hS_univ hS_ssa hS_red using fun z (hz : 0 < measProb u Q z) =>
    hfock h hh1 ν n (st z hz)
  let S_fn (z : Z) (A : Finset (Block d ν)) : ℝ :=
    if hz : 0 < measProb u Q z then S_pos z hz A else 0
  refine ⟨{
    S := S_fn
    ent_empty := fun z => by unfold S_fn; split_ifs with hz; exact hS_empty z hz; rfl
    ent_nonneg := fun z A => by unfold S_fn; split_ifs with hz; exact hS_nn z hz A; exact le_rfl
    ent_ssa := fun z A B => by unfold S_fn; split_ifs with hz; exact hS_ssa z hz A B; simp
    ent_measure := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hT.le
      refine hst_ent.trans_eq ?_
      congr 1; refine Finset.sum_congr rfl fun z _ => ?_
      unfold S_fn; split_ifs with hz
      · rw [hS_univ z hz]
      · simp
    single_block := fun z hz b c_floor Lc hLc hcf_pay hcf_lip => ?_
    glue_pieces := fun m idx sh B hidx_pos hB_disj => ?_
  }⟩
  · -- Single-block bound (Lemmas 2.1 + 2.2(a))
    simp only [S_fn, hz, ↓reduceDIte]
    have hreg_eq : region h (({b} : Finset (Block d ν)).image torLift) = box h (torLift b) := by simp [region]
    have hne_c : (region h (({b} : Finset (Block d ν)).image torLift))ᶜ.Nonempty :=
      board_ne g.dim hh0 fun t ht => by
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_image.mpr ⟨blockToCell c, Finset.mem_univ _, rfl⟩
    obtain ⟨hδ1, hδ2, _⟩ := smallSide_bounds hh1
    have hδ0 : 0 < smallSide h := zero_lt_one.trans_le hδ1
    obtain ⟨cov, hcov_in, hcov_strip, hcov_card⟩ := region_strip_small_cover hr0 hh hne_c
    have hbc_le : ((boundaryCells (({b} : Finset (Block d ν)).image torLift)).card : ℝ) ≤ 1 := by
      have : (boundaryCells (({b} : Finset (Block d ν)).image torLift)).card ≤ 1 :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
      exact_mod_cast this
    have hcov_card1 : (cov.card : ℝ) ≤ cellCoverPrice d g.r * h ^ (d - 1) :=
      hcov_card.trans (mul_le_of_le_one_left (by unfold cellCoverPrice faceCoverPrice; positivity) hbc_le)
    let w_b := Corridor.mask hB (box h (torLift b)) g.r
    have hfits_b : w_b.Fits (region h (({b} : Finset (Block d ν)).image torLift))
        (deep (box h (torLift b)) g.r) (cellPrice d g.r * h ^ (d - 1))
        ((cellPrice d g.r * h ^ (d - 1)) * slopeCost d B_p) := by
      rw [hreg_eq]
      exact mask_fits hB hr0 (measurable_box h (torLift b)) (single_strip g.dim hr0 hh (torLift b))
    have hcov_sub : {y ∈ region h (({b} : Finset (Block d ν)).image torLift) | w_b.u false y ≠ 0} ⊆
        ⋃ s ∈ cov, box (smallSide h) s := by
      rw [hreg_eq]; exact (mask_corridor_sub_strip hB (box h (torLift b))).trans (by rwa [← hreg_eq])
    obtain ⟨red⟩ := hS_red z hz {b} (deep (box h (torLift b)) g.r) w_b _ _ hfits_b
      (smallSide h) hδ1 hδ2 cov hcov_in hcov_sub g.φ g.r g.short
    have hsb := single_block_thermal hT hh hδ0 hB hCsvs (st z hz) b (S_pos z hz {b}) cov hcov_in hcov_card1 red
      c_floor Lc hLc hcf_pay hcf_lip
    -- Identify the expectations of st z hz with measKin, measPhi, measMean!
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
    have hphi_eq : ∑ r, (st z hz).p r * Slice.meanPotential ((st z hz).wave r) (links g.φ h (torLift b) (torLift b)) =
        -measPhi u Q z b := by
      unfold measPhi; rw [neg_neg]
      exact hst_mean z hz _ (fun r σ => hlinks_int g.short b b _ ((st z hz).unit r) σ)
        (fun i σ => (hlinks_int g.short b b _ (u.unit i) σ).bdd_mul
          ((hQ_bm z).meas.aestronglyMeasurable) (.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_of_nonneg ((hQ z).nonneg y)]
            exact (Finset.single_le_sum (fun z' _ => (hQ z').nonneg y) (Finset.mem_univ z)).trans_eq (hQsum y)) |> fun h' => by
          simpa [mul_assoc, mul_left_comm, mul_comm] using h')
    have hcf_eq : ∑ r, (st z hz).p r * Slice.meanPotential ((st z hz).wave r)
          (fun y => c_floor (occupants h (torLift b) y).card) =
        measMean u Q z (fun y => c_floor (occupants h (torLift b) y).card) :=
      hst_mean z hz _ (fun r σ => Tensor.integrable_bm _ hbm_cf σ)
        (fun i σ => Tensor.integrable_bm _ ((hQ_bm z).mul hbm_cf) σ)
    rw [hst_kin z hz b, hphi_eq, hcf_eq] at hsb
    have hC_le : C_single_T ≤ C_cor := le_trans (by linarith) (le_max_left _ _)
    have hmul := mul_le_mul_of_nonneg_right hC_le (show 0 ≤ (1 + Lc) * h ^ (d - 1) by positivity)
    linarith
  · -- Multi-piece shifted corridor gluing bound (Proposition 5.2)!
    let D_orth (j : Fin m) (σ : Fin d → Bool) : Set (Pt d) := region h (S_orth (B j) (sh j) σ)
    have hD_meas (j : Fin m) (σ : Fin d → Bool) : MeasurableSet (D_orth j σ) := measurable_region h _
    have hD_disj (j : Fin m) {σ₁ σ₂ : Fin d → Bool} (hne : σ₁ ≠ σ₂) : Disjoint (D_orth j σ₁) (D_orth j σ₂) :=
      region_disjoint hh0 (S_orth_disjoint (B j) (sh j) hne)
    let m_orth (j : Fin m) (σ : Fin d → Bool) : ℝ :=
      ((boundaryCells (S_orth (B j) (sh j) σ)).card : ℝ) * (cellPrice d g.r * h ^ (d - 1))
    have hstrip (j : Fin m) (σ : Fin d → Bool) : StripBound (D_orth j σ) g.r (m_orth j σ) :=
      strip_packing hr0 hh (board_ne g.dim hh0 (S_orth_sub_board (B j) (sh j) σ))
    let wM (j : Fin m) : Mask d := unionMask hB (D_orth j) hr0 (fun _ _ h => hD_disj j h)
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
    have hfits (j : Fin m) :
        (wM j).Fits (region h ((B j).image torLift)) (⋃ σ, deep (D_orth j σ) g.r)
          (∑ σ, m_orth j σ) ((∑ σ, m_orth j σ) * slopeCost d B_p) := by
      rw [← hD_union_eq j]
      exact unionMask_fits hB (D_orth j) (m_orth j) hr0 (hD_meas j) (fun _ _ h => hD_disj j h) (hstrip j)
    -- Exact small-cube cover inside D_j for each wM j
    obtain ⟨hδ1, hδ2, _⟩ := smallSide_bounds hh1
    have hδ0 : 0 < smallSide h := zero_lt_one.trans_le hδ1
    choose cov_orth hcov_in_orth hcov_orth hcard_orth using fun (j : Fin m) (σ : Fin d → Bool) =>
      region_strip_small_cover hr0 hh (board_ne g.dim hh0 (S_orth_sub_board (B j) (sh j) σ))
    let cov (j : Fin m) : Finset (Site d) := Finset.univ.biUnion (cov_orth j)
    have hcov_in (j : Fin m) : ∀ c ∈ cov j, box (smallSide h) c ⊆ region h ((B j).image torLift) := by
      intro c hc
      obtain ⟨σ, _, hcσ⟩ := Finset.mem_biUnion.mp hc
      rw [← hD_union_eq j]
      exact (hcov_in_orth j σ c hcσ).trans (subset_iUnion (D_orth j) σ)
    have hcov_sub (j : Fin m) :
        {y ∈ region h ((B j).image torLift) | (wM j).u false y ≠ 0} ⊆ ⋃ s ∈ cov j, box (smallSide h) s := by
      rw [← hD_union_eq j]
      intro y hy
      obtain ⟨σ, hyσ⟩ := mem_iUnion.mp (unionMask_corridor_sub hB (D_orth j) hr0 (fun _ _ h => hD_disj j h) hy)
      obtain ⟨s, hs, hyb⟩ := mem_iUnion₂.mp (hcov_orth j σ hyσ)
      exact mem_iUnion₂.mpr ⟨s, Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _, hs⟩, hyb⟩
    have hcov_card (j : Fin m) :
        ((cov j).card : ℝ) ≤
          (∑ σ : Fin d → Bool, ((boundaryCells (S_orth (B j) (sh j) σ)).card : ℝ)) *
            (cellCoverPrice d g.r * h ^ (d - 1)) := by
      calc ((cov j).card : ℝ)
          ≤ ∑ σ : Fin d → Bool, ((cov_orth j σ).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ σ : Fin d → Bool, ((boundaryCells (S_orth (B j) (sh j) σ)).card : ℝ) *
              (cellCoverPrice d g.r * h ^ (d - 1)) := Finset.sum_le_sum fun σ _ => hcard_orth j σ
        _ = _ := (Finset.sum_mul ..).symm
    -- Invoke Published.FockSSA on each piece j!
    let red (j : Fin m) :=
      (hS_red (idx j) (hidx_pos j) (B j) (⋃ σ, deep (D_orth j σ) g.r) (wM j) _ _
        (hfits j) (smallSide h) hδ1 hδ2 (cov j) (hcov_in j) (hcov_sub j)
        (wrapPot g β γ ((ν : ℝ) * h)) _ hv_short).some
    let S_corr_j (j : Fin m) : ℝ := ∑ c ∈ cov j, (red j).S_cube c
    have hmass1 (j : Fin m) : ∑ k, ((red j).kept k).mass = 1 := by
      have h1 := (red j).law (fun _ => 1)
      simp only [mul_one, (wM j).mass, fun r => ((st (idx j) (hidx_pos j)).unit r).1,
        (st (idx j) (hidx_pos j)).trace] at h1
      exact h1
    -- Apply corridor_grand_limit!
    have hlim := corridor_grand_limit hT hβ hγ hh1 hγL hν hBdd_wrap m sh B hB_disj
      (fun j => S_pos (idx j) (hidx_pos j) (B j)) S_corr_j
      (fun j => (red j).kept) hmass1 (fun j => (red j).subadd)
    -- Express each piece's LHS via st (idx j) (hidx_pos j) and sharp_eq_block_sum!
    let V_att (j : Fin m) (c : Cell d ν) : ℝ :=
      ∑ r, (st (idx j) (hidx_pos j)).p r * (wM j).amount ((st (idx j) (hidx_pos j)).wave r) h (blockToCell (cellToBlock c - sh j))
    let U_sharp (j : Fin m) (c : Cell d ν) : ℝ :=
      if cellToBlock c - sh j ∈ B j then measNum u Q (idx j) (cellToBlock c - sh j) else 0
    have hcell_eq (j : Fin m) (c : Cell d ν) :
        ∑ k, ((red j).kept k).cell (blockToCell (cellToBlock c - sh j)) = V_att j c :=
      (red j).cellForm (blockToCell (cellToBlock c - sh j))
    have hpay_eq (j : Fin m) :
        x * (∑ k, ((red j).kept k).mass * (k.val : ℝ)) - (∑ k, ((red j).kept k).energy) =
        ∑ r, (st (idx j) (hidx_pos j)).p r * (wM j).payoff g (wrapPot g β γ ((ν : ℝ) * h)) x ((st (idx j) (hidx_pos j)).wave r) := by
      rw [(red j).law (fun k => (k : ℝ)), (red j).localForm]
      unfold Mask.payoff Kac.share
      simp_rw [Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hsharp_j (j : Fin m) :
        x * (∑ b ∈ B j, measNum u Q (idx j) b) - (∑ b ∈ B j, measKin u hD hQ (idx j) b) -
          (∑ b ∈ B j, ∑ c ∈ B j, measPair (β := β) (γ := γ) u Q (idx j) b c) / 2 =
        ∑ r, (st (idx j) (hidx_pos j)).p r *
          sharp g (wrapPot g β γ ((ν : ℝ) * h)) x ((st (idx j) (hidx_pos j)).wave r) (region h ((B j).image torLift)) := by
      have hnum_eq (b : Block d ν) :
          measNum u Q (idx j) b =
            ∑ r, (st (idx j) (hidx_pos j)).p r * Slice.meanPotential ((st (idx j) (hidx_pos j)).wave r) (number h (torLift b)) :=
        (hst_mean (idx j) (hidx_pos j) _ (fun r σ => Tensor.integrable_bm _ (number_bm h (torLift b)) σ)
          (fun i σ => Tensor.integrable_bm _ ((hQ_bm (idx j)).mul (number_bm h (torLift b))) σ)).symm
      have hpair_eq (b c : Block d ν) :
          -measPair (β := β) (γ := γ) u Q (idx j) b c =
            ∑ r, (st (idx j) (hidx_pos j)).p r * Slice.meanPotential ((st (idx j) (hidx_pos j)).wave r)
              (links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift c)) := by
        unfold measPair; rw [neg_neg]
        exact (hst_mean (idx j) (hidx_pos j) _
          (fun r σ => hlinks_int hv_short b c _ ((st (idx j) (hidx_pos j)).unit r) σ)
          (fun i σ => (hlinks_int hv_short b c _ (u.unit i) σ).bdd_mul
            ((hQ_bm (idx j)).meas.aestronglyMeasurable) (.of_forall fun y => by
              rw [Real.norm_eq_abs, abs_of_nonneg ((hQ (idx j)).nonneg y)]
              exact (Finset.single_le_sum (fun z' _ => (hQ z').nonneg y) (Finset.mem_univ (idx j))).trans_eq (hQsum y)) |> fun h' => by
            simpa [mul_assoc, mul_left_comm, mul_comm] using h')).symm
      have hr (r : (st (idx j) (hidx_pos j)).Index) :
          sharp g (wrapPot g β γ ((ν : ℝ) * h)) x ((st (idx j) (hidx_pos j)).wave r) (region h ((B j).image torLift)) =
          x * (∑ b ∈ B j, Slice.meanPotential ((st (idx j) (hidx_pos j)).wave r) (number h (torLift b))) -
          (∑ b ∈ B j, blockKin g h ((st (idx j) (hidx_pos j)).wave r) b) +
          (1 / 2) * (∑ b ∈ B j, ∑ c ∈ B j, Slice.meanPotential ((st (idx j) (hidx_pos j)).wave r)
            (links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift c))) :=
        sharp_eq_block_sum hv_short hh0 _ (fun σ => (((st (idx j) (hidx_pos j)).unit r).2.1 σ).mono fun _ hy hne => (hy hne).1) (B j)
      simp_rw [hr, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hT1 : x * (∑ b ∈ B j, measNum u Q (idx j) b) =
          ∑ r, (st (idx j) (hidx_pos j)).p r * (x * ∑ b ∈ B j, Slice.meanPotential ((st (idx j) (hidx_pos j)).wave r) (number h (torLift b))) := by
        simp_rw [hnum_eq, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => by ring
      have hT2 : ∑ b ∈ B j, measKin u hD hQ (idx j) b =
          ∑ r, (st (idx j) (hidx_pos j)).p r * (∑ b ∈ B j, blockKin g h ((st (idx j) (hidx_pos j)).wave r) b) := by
        simp_rw [← hst_kin (idx j) (hidx_pos j), Finset.mul_sum]; rw [Finset.sum_comm]
      have hT3 : -(∑ b ∈ B j, ∑ c ∈ B j, measPair (β := β) (γ := γ) u Q (idx j) b c) / 2 =
          ∑ r, (st (idx j) (hidx_pos j)).p r * ((1 / 2) * ∑ b ∈ B j, ∑ c ∈ B j,
            Slice.meanPotential ((st (idx j) (hidx_pos j)).wave r) (links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift c))) := by
        rw [← Finset.sum_neg_distrib]; simp_rw [← Finset.sum_neg_distrib, hpair_eq]
        rw [Finset.sum_div]; simp_rw [Finset.sum_div]
        rw [Finset.sum_comm]; conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      linarith [hT1, hT2, hT3]
    -- Compare U_sharp and V_att via tor_bonus_loss (same as TorusZeroSystem!)
    have hV_nn (j : Fin m) (c : Cell d ν) : 0 ≤ V_att j c :=
      Finset.sum_nonneg fun r _ => mul_nonneg ((st (idx j) (hidx_pos j)).nonneg r) (Mask.nonneg_amount (wM j) _ h _)
    have hsharp_cnt_eq (j : Fin m) (c : Cell d ν) :
        U_sharp j c = ∑ r, (st (idx j) (hidx_pos j)).p r *
          sharpCount ((st (idx j) (hidx_pos j)).wave r) (region h ((B j).image torLift)) h (blockToCell (cellToBlock c - sh j)) := by
      let b := cellToBlock c - sh j
      by_cases hb : b ∈ B j
      · simp only [U_sharp, b, hb, ite_true]
        have hsc (r : (st (idx j) (hidx_pos j)).Index) :
            sharpCount ((st (idx j) (hidx_pos j)).wave r) (region h ((B j).image torLift)) h (blockToCell b) =
            Slice.meanPotential ((st (idx j) (hidx_pos j)).wave r) (number h (torLift b)) := by
          unfold sharpCount Slice.meanPotential
          refine Finset.sum_congr rfl fun σ _ => integral_congr_ae (.of_forall fun y => congrArg (· * _) ?_)
          unfold localCount unitCell number
          have hfilt : (selected (region h ((B j).image torLift)) y).filter (fun k => y k ∈ box h (index (blockToCell b))) =
              occupants h (torLift b) y := by
            ext k; simp only [Finset.mem_filter, mem_selected, occupants]
            have hidx : index (blockToCell b) = torLift b := rfl
            rw [hidx]; exact ⟨fun h => h.2, fun h => ⟨mem_iUnion₂.mpr ⟨torLift b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, h⟩, h⟩⟩
          change ∑ i ∈ selected (region h ((B j).image torLift)) y,
            (if y i ∈ box h (index (blockToCell b)) then (1 : ℝ) else 0) = ((occupants h (torLift b) y).card : ℝ)
          rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
        change measNum u Q (idx j) b =
          ∑ r, (st (idx j) (hidx_pos j)).p r * sharpCount ((st (idx j) (hidx_pos j)).wave r) (region h ((B j).image torLift)) h (blockToCell b)
        simp_rw [hsc]
        exact (hst_mean (idx j) (hidx_pos j) _ (fun r σ => Tensor.integrable_bm _ (number_bm h (torLift b)) σ)
          (fun i σ => Tensor.integrable_bm _ ((hQ_bm (idx j)).mul (number_bm h (torLift b))) σ)).symm
      · simp only [U_sharp, b, hb, ite_false]
        symm; refine Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _ ?_
        refine sharp_absent h (blockToCell b) ?_ _
        refine region_box_disjoint hh0 fun hmem => hb ?_
        obtain ⟨b', hb', heq⟩ := Finset.mem_image.mp hmem
        have hbb : b' = b := funext fun a => by
          have ha := congrFun heq a; simp only [torLift, index, blockToCell, Nat.cast_inj] at ha
          exact (ZMod.val_injective ν) ha
        exact hbb ▸ hb'
    have hV_le_U (j : Fin m) (c : Cell d ν) : V_att j c ≤ U_sharp j c := by
      rw [hsharp_cnt_eq j c]
      exact Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
        (Mask.amount_le (hfits j) ((st (idx j) (hidx_pos j)).unit r) h _) ((st (idx j) (hidx_pos j)).nonneg r)
    have hU_cap (c : Cell d ν) : ∑ j : Fin m, U_sharp j c ≤ cellCount d h := by
      by_cases hex : ∃ j₀ : Fin m, cellToBlock c - sh j₀ ∈ B j₀
      · obtain ⟨j₀, hj₀⟩ := hex
        have hother (j : Fin m) (hne : j ≠ j₀) : cellToBlock c - sh j ∉ B j := fun hj =>
          Finset.disjoint_left.mp (hB_disj j j₀ hne)
            (Finset.mem_image.mpr ⟨cellToBlock c - sh j, hj, sub_add_cancel _ _⟩)
            (Finset.mem_image.mpr ⟨cellToBlock c - sh j₀, hj₀, sub_add_cancel _ _⟩)
        rw [Finset.sum_eq_single j₀ (fun j _ hne => by simp [U_sharp, hother j hne]) (by simp),
          hsharp_cnt_eq j₀ c]
        calc _ ≤ ∑ r, (st (idx j₀) (hidx_pos j₀)).p r * cellCount d h :=
              Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
                (sharp_cap ((st (idx j₀) (hidx_pos j₀)).unit r) (measurable_region h _) hh0 _)
                ((st (idx j₀) (hidx_pos j₀)).nonneg r)
          _ = cellCount d h := by rw [← Finset.sum_mul, (st (idx j₀) (hidx_pos j₀)).trace, one_mul]
      · push Not at hex; simp [U_sharp, hex, cellCount_nonneg hh0.le]
    have hloss_j (j : Fin m) : ∑ c : Cell d ν, (U_sharp j c - V_att j c) ≤ ∑ σ, m_orth j σ := by
      simp_rw [hsharp_cnt_eq j, V_att, ← Finset.sum_sub_distrib, ← mul_sub]
      rw [Finset.sum_comm]
      calc _ ≤ ∑ r, (st (idx j) (hidx_pos j)).p r * (∑ σ, m_orth j σ) := Finset.sum_le_sum fun r _ => by
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ ((st (idx j) (hidx_pos j)).nonneg r)
            let e_cell : Cell d ν ≃ Cell d ν :=
              { toFun := fun c => blockToCell (cellToBlock c - sh j)
                invFun := fun c => blockToCell (cellToBlock c + sh j)
                left_inv := fun c => by simp [blockToCell_left_inv, blockToCell_right_inv]
                right_inv := fun c => by simp [blockToCell_left_inv, blockToCell_right_inv] }
            have hreidx : ∑ c : Cell d ν,
                (sharpCount ((st (idx j) (hidx_pos j)).wave r) (region h ((B j).image torLift)) h (blockToCell (cellToBlock c - sh j)) -
                  (wM j).amount ((st (idx j) (hidx_pos j)).wave r) h (blockToCell (cellToBlock c - sh j))) =
                ∑ c : Cell d ν,
                  (sharpCount ((st (idx j) (hidx_pos j)).wave r) (region h ((B j).image torLift)) h c -
                    (wM j).amount ((st (idx j) (hidx_pos j)).wave r) h c) :=
              Finset.sum_equiv e_cell (fun _ => by simp) (fun _ _ => rfl)
            rw [hreidx]
            exact Mask.total_loss (hfits j) ((st (idx j) (hidx_pos j)).unit r) hh0 ν
        _ = ∑ σ, m_orth j σ := by rw [← Finset.sum_mul, (st (idx j) (hidx_pos j)).trace, one_mul]
    have hbon_eq :
        ∑ j₁ : Fin m, ∑ j₂ : Fin m, (if j₁ ≠ j₂ then
          ∑ b ∈ B j₁, ∑ c ∈ B j₂,
            torLowKac g β γ h ((b + sh j₁) - (c + sh j₂)) * measNum u Q (idx j₁) b * measNum u Q (idx j₂) c
          else 0) = torBonus g β γ h U_sharp := by
      rw [Finset.sum_comm]; unfold torBonus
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
          rw [hstep1]; symm
          calc ∑ c ∈ B j₂, ∑ b ∈ B j₁,
                torLowKac g β γ h ((b + sh j₁) - (c + sh j₂)) * (measNum u Q (idx j₂) c * measNum u Q (idx j₁) b)
              = ∑ c ∈ B j₂, ∑ b : Block d ν,
                torLowKac g β γ h ((b + sh j₁) - (c + sh j₂)) *
                  ((if c ∈ B j₂ then measNum u Q (idx j₂) c else 0) *
                   (if b ∈ B j₁ then measNum u Q (idx j₁) b else 0)) := by
                refine Finset.sum_congr rfl fun c hc => ?_
                calc _ = ∑ b ∈ B j₁, torLowKac g β γ h ((b + sh j₁) - (c + sh j₂)) *
                      ((if c ∈ B j₂ then measNum u Q (idx j₂) c else 0) *
                       (if b ∈ B j₁ then measNum u Q (idx j₁) b else 0)) :=
                      Finset.sum_congr rfl fun b hb => by rw [ite_eq_left hc, ite_eq_left hb]
                  _ = _ := Finset.sum_subset (Finset.subset_univ (B j₁)) fun b _ hb => by rw [ite_eq_right hb, mul_zero, mul_zero]
            _ = _ := Finset.sum_subset (Finset.subset_univ (B j₂)) fun c _ hc => Finset.sum_eq_zero fun b _ => by rw [ite_eq_right hc, zero_mul, mul_zero]
        rw [hrhs, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
      · rw [ite_eq_right (fun h => hne h.symm), ite_eq_right hne]
    -- Combine corridor_energy_with_kin + multi_cube_svsT + corridor_grand_limit + tor_bonus_loss + orthant_boundary_le!
    have hcor_j (j : Fin m) :
        (∑ r, (st (idx j) (hidx_pos j)).p r *
          sharp g (wrapPot g β γ ((ν : ℝ) * h)) x ((st (idx j) (hidx_pos j)).wave r) (region h ((B j).image torLift))) +
        g.T * S_corr_j j ≤
        (∑ r, (st (idx j) (hidx_pos j)).p r *
          (wM j).payoff g (wrapPot g β γ ((ν : ℝ) * h)) x ((st (idx j) (hidx_pos j)).wave r)) +
        (|x| + C_row + g.K * slopeCost d B_p) * (∑ σ, m_orth j σ) + C_svs * ((cov j).card : ℝ) := by
      have h1 := corridor_energy_with_kin (μ := x) (hfits j) hv_short (st (idx j) (hidx_pos j)) hCrow_nn hrow_wrap
      have h2 := multi_cube_svsT hδ0 (hcov_in j) (red j)
      linarith
    have hsum_cor := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hcor_j j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_cor
    have hbon_loss := tor_bonus_loss (g := g) hβ hγ hh1 hγh1 hV_nn hV_le_U hU_cap
    have hsum_loss := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hloss_j j
    have hbon_mul := mul_le_mul_of_nonneg_left hsum_loss (show 0 ≤ β * ((d : ℝ) + 3) ^ d by positivity)
    have horth := orthant_boundary_le (by have := g.dim; omega) sh B hB_disj
    have hsum_m : ∑ j : Fin m, ∑ σ : Fin d → Bool, m_orth j σ ≤
        (cellPrice d g.r * h ^ (d - 1)) *
          (4 * (d : ℝ) * (ν : ℝ) ^ (d - 1) + (1 + 2 * (d : ℝ)) * ∑ j : Fin m, ((torBoundary (B j)).card : ℝ)) := by
      unfold m_orth; simp_rw [← Finset.sum_mul]
      rw [mul_comm (cellPrice d g.r * h ^ (d - 1))]
      exact mul_le_mul_of_nonneg_right horth (by unfold cellPrice facePrice; positivity)
    have hsum_cov : ∑ j : Fin m, ((cov j).card : ℝ) ≤
        (cellCoverPrice d g.r * h ^ (d - 1)) *
          (4 * (d : ℝ) * (ν : ℝ) ^ (d - 1) + (1 + 2 * (d : ℝ)) * ∑ j : Fin m, ((torBoundary (B j)).card : ℝ)) := by
      calc ∑ j : Fin m, ((cov j).card : ℝ)
          ≤ ∑ j : Fin m, (∑ σ : Fin d → Bool, ((boundaryCells (S_orth (B j) (sh j) σ)).card : ℝ)) *
              (cellCoverPrice d g.r * h ^ (d - 1)) := Finset.sum_le_sum fun j _ => hcov_card j
        _ = (cellCoverPrice d g.r * h ^ (d - 1)) *
              ∑ j : Fin m, ∑ σ : Fin d → Bool, ((boundaryCells (S_orth (B j) (sh j) σ)).card : ℝ) := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left horth (by unfold cellCoverPrice faceCoverPrice; positivity)
    have htot_err :
        (|x| + C_row + g.K * slopeCost d B_p + β * ((d : ℝ) + 3) ^ d) * (∑ j : Fin m, ∑ σ, m_orth j σ) +
        C_svs * (∑ j : Fin m, ((cov j).card : ℝ)) ≤
        C_cor * h ^ (d - 1) * (((ν : ℝ) ^ (d - 1)) + ∑ j : Fin m, ((torBoundary (B j)).card : ℝ)) := by
      have hcoeff : |x| + C_row + g.K * slopeCost d B_p + β * ((d : ℝ) + 3) ^ d ≤
          M_bnd + C_row + g.K * slopeCost d B_p + M_bnd * ((d : ℝ) + 3) ^ d := by
        have : 0 ≤ ((d : ℝ) + 3) ^ d := by positivity
        nlinarith
      have h1 := mul_le_mul hcoeff hsum_m
        (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun σ _ => by unfold m_orth cellPrice facePrice; positivity)
        (by unfold slopeCost; have := g.kinetic_pos; positivity)
      have h2 := mul_le_mul_of_nonneg_left hsum_cov hCsvs.le
      have h4d : 4 * (d : ℝ) * (ν : ℝ) ^ (d - 1) + (1 + 2 * (d : ℝ)) * ∑ j : Fin m, ((torBoundary (B j)).card : ℝ) ≤
          (4 * (d : ℝ) + 1) * ((ν : ℝ) ^ (d - 1) + ∑ j : Fin m, ((torBoundary (B j)).card : ℝ)) := by
        have h1' : 0 ≤ (ν : ℝ) ^ (d - 1) := by positivity
        have h2' : 0 ≤ ∑ j : Fin m, ((torBoundary (B j)).card : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        nlinarith
      have hC_ge : (4 * (d : ℝ) + 1) * C_step_T ≤ C_cor := le_trans (by linarith) (le_max_right _ _)
      have hCstep_nn : 0 ≤ C_step_T := by
        unfold C_step_T cellPrice facePrice cellCoverPrice faceCoverPrice slopeCost
        have := g.kinetic_pos; positivity
      calc _ ≤ C_step_T * h ^ (d - 1) *
              (4 * (d : ℝ) * (ν : ℝ) ^ (d - 1) + (1 + 2 * (d : ℝ)) * ∑ j : Fin m, ((torBoundary (B j)).card : ℝ)) := by
            have hadd := add_le_add h1 h2
            refine hadd.trans_eq ?_; unfold C_step_T; ring
        _ ≤ C_step_T * h ^ (d - 1) * ((4 * (d : ℝ) + 1) * ((ν : ℝ) ^ (d - 1) + ∑ j : Fin m, ((torBoundary (B j)).card : ℝ))) :=
            mul_le_mul_of_nonneg_left h4d (by positivity)
        _ = ((4 * (d : ℝ) + 1) * C_step_T) * h ^ (d - 1) * ((ν : ℝ) ^ (d - 1) + ∑ j : Fin m, ((torBoundary (B j)).card : ℝ)) := by ring
        _ ≤ C_cor * h ^ (d - 1) * ((ν : ℝ) ^ (d - 1) + ∑ j : Fin m, ((torBoundary (B j)).card : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (by positivity))
              (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
    -- Final algebra combining all pieces!
    have hlim_rew :
        (∑ j : Fin m, (∑ r, (st (idx j) (hidx_pos j)).p r *
          (wM j).payoff g (wrapPot g β γ ((ν : ℝ) * h)) x ((st (idx j) (hidx_pos j)).wave r))) +
        (∑ j : Fin m, g.T * S_pos (idx j) (hidx_pos j) (B j)) -
        (∑ j : Fin m, g.T * S_corr_j j) +
        torBonus g β γ h V_att / 2 ≤
        wrapTot g β γ x ((ν : ℝ) * h) := by
      have h1 : (∑ j : Fin m, (x * (∑ k, ((red j).kept k).mass * (k.val : ℝ)) -
          (∑ k, ((red j).kept k).energy) + g.T * (S_pos (idx j) (hidx_pos j) (B j) - S_corr_j j))) =
        (∑ j : Fin m, (∑ r, (st (idx j) (hidx_pos j)).p r *
          (wM j).payoff g (wrapPot g β γ ((ν : ℝ) * h)) x ((st (idx j) (hidx_pos j)).wave r))) +
        (∑ j : Fin m, g.T * S_pos (idx j) (hidx_pos j) (B j)) -
        (∑ j : Fin m, g.T * S_corr_j j) := by
        simp_rw [hpay_eq, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
      have h2 : torBonus g β γ h (fun j c => ∑ k, ((red j).kept k).cell (blockToCell (cellToBlock c - sh j))) =
          torBonus g β γ h V_att := by
        congr 1; funext j c; exact hcell_eq j c
      rw [h1, h2] at hlim
      exact hlim
    have hlhs_rew :
        ∑ j : Fin m, (x * (∑ b ∈ B j, measNum u Q (idx j) b) -
          (∑ b ∈ B j, measKin u hD hQ (idx j) b) -
          (∑ b ∈ B j, ∑ c ∈ B j, measPair (β := β) (γ := γ) u Q (idx j) b c) / 2 +
          g.T * S_fn (idx j) (B j)) =
        (∑ j : Fin m, ∑ r, (st (idx j) (hidx_pos j)).p r *
          sharp g (wrapPot g β γ ((ν : ℝ) * h)) x ((st (idx j) (hidx_pos j)).wave r) (region h ((B j).image torLift))) +
        ∑ j : Fin m, g.T * S_pos (idx j) (hidx_pos j) (B j) := by
      rw [Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => hsharp_j j
      · exact Finset.sum_congr rfl fun j _ => by simp only [S_fn, hidx_pos j, ↓reduceDIte]
    have hTcorr_eq : ∑ j : Fin m, g.T * S_corr_j j = g.T * ∑ j : Fin m, S_corr_j j :=
      (Finset.mul_sum ..).symm
    rw [hTcorr_eq] at hlim_rew
    rw [hlhs_rew, hbon_eq]
    linarith [hsum_cor, hlim_rew, hbon_loss, hbon_mul, htot_err]

end QuantumVDW.TwoPhase
