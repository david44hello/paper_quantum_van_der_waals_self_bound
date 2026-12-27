module

public import QuantumVDW.PointwiseCharge

/-!
# Proof of the finite occupation problem and both ground-state theorems
## version 0.10 — 20261226. Integrates the pointwise occupation charges over the joint law of positions and compact labels, chooses one uniform cut layer via WallLayer.choose_cut, and discharges Walls.OccupationProblem to prove Theorems 1.3 and 1.4 without own assumptions.
-/

@[expose] public section
open Set Finset MeasureTheory
noncomputable section
namespace QuantumVDW.Walls
open Kac Corridor Glue Packing Slice

variable {d n : ℕ}

/-! ## Integration bridge for joint position-label expectations -/

section JointMean

variable {g : Gas d} {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
  {U : Set (Pt d)} {ψ : Sector g n}

def jointMean (M : Field d n I) (ψ : Sector g n)
    (G : (I → Fin 2) → Position d n → ℝ) : ℝ :=
  meanPotential ψ fun x => ∑ lbl : I → Fin 2, Measurement.familyProb label (M.value x) lbl * G lbl x

lemma bm_of_positive (M : Field d n I) {H : Finset I → Position d n → ℝ}
    (hH : ∀ S, BM (H S)) : BM (fun x => H (M.positive x) x) := by
  have heq : (fun x => H (M.positive x) x) =
      fun x => ∑ S : Finset I, if M.positive x = S then H S x else 0 := by
    funext x
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [heq]
  exact BM.sum Finset.univ fun S _ => BM.ite (M.positive_meas S) (hH S) (BM.const 0)

lemma bm_localCost (V c r h : ℝ) (b : Site d) :
    BM (fun x : Position d n => Wide.localCost V c r (number h b x)) := by
  obtain ⟨hm, C, hC⟩ := number_bm (n := n) h b
  refine ⟨?_, |c * V| * (C / |V| + (C / |V| + |r|) ^ 2), fun x => ?_⟩
  · unfold Wide.localCost Wide.pay
    exact measurable_const.mul ((hm.div_const V).min (((hm.div_const V).sub measurable_const).pow_const 2))
  · unfold Wide.localCost Wide.pay
    have h1 : |number h b x / V| ≤ C / |V| := by
      rw [abs_div]; exact div_le_div_of_nonneg_right (hC x) (abs_nonneg V)
    have h2 : |(number h b x / V - r) ^ 2| ≤ (C / |V| + |r|) ^ 2 := by
      rw [abs_pow]
      have : |number h b x / V - r| ≤ C / |V| + |r| :=
        (abs_sub _ _).trans (add_le_add h1 le_rfl)
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rcases le_total (number h b x / V) ((number h b x / V - r) ^ 2) with hle | hle
    · rw [min_eq_left hle]; linarith [sq_nonneg (C / |V| + |r|)]
    · rw [min_eq_right hle]
      have hnn : 0 ≤ C / |V| := div_nonneg ((abs_nonneg _).trans (hC x)) (abs_nonneg V)
      linarith

lemma bm_deviation (h ρ : ℝ) (b : Site d) :
    BM (fun x : Position d n => (number h b x - ρ) ^ 2) := by
  have hb := (number_bm (n := n) h b).sub (BM.const ρ)
  simpa only [sq] using hb.mul hb

lemma bm_gap (h : ℝ) (b a : Site d) :
    BM (fun x : Position d n => (number h b x - number h a x) ^ 2) := by
  have hb := (number_bm (n := n) h b).sub (number_bm h a)
  simpa only [sq] using hb.mul hb

lemma bm_zPay (g : Gas d) (α γ h r c : ℝ) (T : Finset (Site d)) (b : Site d) :
    BM (fun x : Position d n => zPay g α γ h r c T (fun y => number h y x / h ^ d) b) := by
  have h1 : BM (fun x : Position d n => c * Wide.pay r (number h b x / h ^ d)) := by
    by_cases hh : h ^ d = 0
    · simp only [hh, div_zero]; exact BM.const _
    · have heq : (fun x : Position d n => c * Wide.pay r (number h b x / h ^ d)) =
          fun x => (1 / h ^ d) * Wide.localCost (h ^ d) c r (number h b x) := by
        funext x; unfold Wide.localCost; field_simp [hh]
      rw [heq]
      exact (BM.const _).mul (bm_localCost (h ^ d) c r h b)
  refine h1.add ((BM.const _).mul (BM.sum T fun a _ => ?_))
  have hdiff : BM (fun x : Position d n => (number h b x / h ^ d - number h a x / h ^ d) ^ 2) := by
    have hb := ((number_bm (n := n) h b).mul (BM.const (h ^ d)⁻¹)).sub
      ((number_bm h a).mul (BM.const (h ^ d)⁻¹))
    simpa only [div_eq_mul_inv, sq] using hb.mul hb
  exact (BM.const _).mul hdiff

lemma bm_joint (M : Field d n I) {G : (I → Fin 2) → Position d n → ℝ}
    (hG : ∀ lbl, BM (G lbl)) :
    BM (fun x => ∑ lbl : I → Fin 2, Measurement.familyProb label (M.value x) lbl * G lbl x) :=
  BM.sum Finset.univ fun lbl _ => (M.family_bm lbl).mul (hG lbl)

lemma sum_raw_eq_jointMean (M : Field d n I) (F : (I → Fin 2) → Z) (ψ : Sector g n)
    {Φ : Z → Position d n → ℝ} (hΦ : ∀ z, BM (Φ z)) :
    ∑ z, M.raw F ψ z (Φ z) = jointMean M ψ (fun lbl x => Φ (F lbl) x) := by
  unfold Field.raw jointMean meanPotential
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hi z : Integrable (fun x =>
      Measurement.partitionProb label F (M.value x) z * Φ z x * ‖ψ.val σ x‖ ^ 2) :=
    Tensor.integrable_bm ψ ((M.prob_bound F z).mul (hΦ z)) σ
  rw [← integral_finsetSum _ fun z _ => hi z]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [← Finset.sum_mul]
  congr 1
  unfold Measurement.partitionProb
  simp_rw [Finset.sum_mul]
  have heq : ∑ z : Z, ∑ lbl ∈ Finset.univ.filter (fun lbl => F lbl = z),
      Measurement.familyProb label (M.value x) lbl * Φ z x =
      ∑ z : Z, ∑ lbl ∈ Finset.univ.filter (fun lbl => F lbl = z),
        Measurement.familyProb label (M.value x) lbl * Φ (F lbl) x := by
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun lbl hlbl => ?_
    rw [(Finset.mem_filter.mp hlbl).2]
  rw [heq]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

lemma areaAt_eq_jointMean (M : Field d n I) (hp : g.normalized U ψ) (R j : ℕ) :
    M.areaAt hp R j =
      jointMean M ψ (fun lbl x => count (wall M.loc R lbl) (M.occupied (M.positive x)) R j) := by
  rw [Field.areaAt, M.area_eq hp R j]
  unfold Field.expectedArea area Law.mean draws jointMean
  rfl

lemma hiddenAt_eq_jointMean (M : Field d n I) (hp : g.normalized U ψ) (R j : ℕ) :
    M.hiddenAt hp R j =
      jointMean M ψ (fun lbl x =>
        ((hiddenCells (wall M.loc R lbl) (M.occupied (M.positive x)) R j).card : ℝ)) := by
  unfold Field.hiddenAt Law.mean Field.law
  dsimp only
  rw [M.expectation ψ]
  unfold jointMean
  congr 1
  funext x
  exact M.cond_mean x fun a => ((hiddenCells (M.walls R a) (M.sites a) R j).card : ℝ)

lemma jointMean_of_indep (M : Field d n I) (ψ : Sector g n) (f : Position d n → ℝ) :
    jointMean M ψ (fun _ x => f x) = meanPotential ψ f := by
  unfold jointMean meanPotential
  refine Finset.sum_congr rfl fun σ _ => integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [← Finset.sum_mul]
  have h1 : ∑ lbl : I → Fin 2, Measurement.familyProb label (M.value x) lbl = 1 :=
    (draws (M.value x)).total
  rw [h1, one_mul]

lemma jointMean_add (M : Field d n I) (ψ : Sector g n)
    {G₁ G₂ : (I → Fin 2) → Position d n → ℝ}
    (h1 : ∀ lbl, BM (G₁ lbl)) (h2 : ∀ lbl, BM (G₂ lbl)) :
    jointMean M ψ (fun lbl x => G₁ lbl x + G₂ lbl x) =
      jointMean M ψ G₁ + jointMean M ψ G₂ := by
  unfold jointMean meanPotential
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_add (Tensor.integrable_bm ψ (bm_joint M h1) σ)
    (Tensor.integrable_bm ψ (bm_joint M h2) σ)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [mul_add, Finset.sum_add_distrib, add_mul]

lemma jointMean_sub (M : Field d n I) (ψ : Sector g n)
    {G₁ G₂ : (I → Fin 2) → Position d n → ℝ}
    (h1 : ∀ lbl, BM (G₁ lbl)) (h2 : ∀ lbl, BM (G₂ lbl)) :
    jointMean M ψ (fun lbl x => G₁ lbl x - G₂ lbl x) =
      jointMean M ψ G₁ - jointMean M ψ G₂ := by
  unfold jointMean meanPotential
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_sub (Tensor.integrable_bm ψ (bm_joint M h1) σ)
    (Tensor.integrable_bm ψ (bm_joint M h2) σ)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [mul_sub, Finset.sum_sub_distrib, sub_mul]

lemma jointMean_const_mul (M : Field d n I) (ψ : Sector g n) (a : ℝ)
    (G : (I → Fin 2) → Position d n → ℝ) :
    jointMean M ψ (fun lbl x => a * G lbl x) = a * jointMean M ψ G := by
  unfold jointMean meanPotential
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  have : ∑ lbl : I → Fin 2, Measurement.familyProb label (M.value x) lbl * (a * G lbl x) =
      a * ∑ lbl : I → Fin 2, Measurement.familyProb label (M.value x) lbl * G lbl x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [this, mul_assoc]

lemma jointMean_sum {ι : Type*} (M : Field d n I) (ψ : Sector g n) (s : Finset ι)
    {G : ι → (I → Fin 2) → Position d n → ℝ} (hG : ∀ k ∈ s, ∀ lbl, BM (G k lbl)) :
    jointMean M ψ (fun lbl x => ∑ k ∈ s, G k lbl x) = ∑ k ∈ s, jointMean M ψ (G k) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [jointMean, meanPotential]
  | insert a s ha ih =>
    have hG1 : ∀ lbl, BM (G a lbl) := hG a (Finset.mem_insert_self a s)
    have hGs : ∀ lbl, BM (fun x => ∑ k ∈ s, G k lbl x) := fun lbl =>
      BM.sum s fun k hk => hG k (Finset.mem_insert_of_mem hk) lbl
    simp only [Finset.sum_insert ha]
    rw [jointMean_add M ψ hG1 hGs, ih (fun k hk => hG k (Finset.mem_insert_of_mem hk))]

lemma jointMean_mono_ae (M : Field d n I) (hp : g.normalized U ψ)
    {G₁ G₂ : (I → Fin 2) → Position d n → ℝ}
    (h1 : ∀ lbl, BM (G₁ lbl)) (h2 : ∀ lbl, BM (G₂ lbl))
    (hle : ∀ x, separated x → (∀ k, x k ∈ U) → ∀ lbl,
      0 < Measurement.familyProb label (M.value x) lbl → G₁ lbl x ≤ G₂ lbl x) :
    jointMean M ψ G₁ ≤ jointMean M ψ G₂ := by
  unfold jointMean meanPotential
  refine Finset.sum_le_sum fun σ _ => ?_
  refine integral_mono_ae (Tensor.integrable_bm ψ (bm_joint M h1) σ)
    (Tensor.integrable_bm ψ (bm_joint M h2) σ) ?_
  filter_upwards [hp.2.1 σ] with x hx
  by_cases h0 : ψ.val σ x = 0
  · simp [h0]
  obtain ⟨hsep, hin⟩ := hx h0
  refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun lbl _ => ?_) (sq_nonneg _)
  have hnn : 0 ≤ Measurement.familyProb label (M.value x) lbl := (draws (M.value x)).nonneg lbl
  rcases hnn.eq_or_lt with hz | hpos
  · simp [← hz]
  · exact mul_le_mul_of_nonneg_left (hle x hsep hin lbl hpos) hpos.le

lemma discard_eq_meanPotential (g : Gas d) {α γ h r c : ℝ} (hh : 0 < h)
    (ψ : Sector g n) (T : Finset (Site d)) :
    Corridor.discard g α γ h r c ψ T =
      h ^ d * meanPotential ψ (fun x =>
        ∑ b ∈ T, zPay g α γ h r c T (fun y => number h y x / h ^ d) b) := by
  unfold Corridor.discard penalty Corridor.diff meanPotential
  rw [Finset.mul_sum]
  have h1 : (∑ b ∈ T, ∑ σ, ∫ x, Wide.localCost (h ^ d) c r (number h b x) * ‖ψ.val σ x‖ ^ 2) +
      ∑ b ∈ T, ∑ a ∈ T, linkFactor g α γ h (a - b) / 4 *
        ∑ σ, ∫ x, (number h b x - number h a x) ^ 2 * ‖ψ.val σ x‖ ^ 2 =
      ∑ σ, ((∑ b ∈ T, ∫ x, Wide.localCost (h ^ d) c r (number h b x) * ‖ψ.val σ x‖ ^ 2) +
        ∑ b ∈ T, ∑ a ∈ T, linkFactor g α γ h (a - b) / 4 *
          ∫ x, (number h b x - number h a x) ^ 2 * ‖ψ.val σ x‖ ^ 2) := by
    rw [Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_comm
    · simp_rw [Finset.mul_sum]
      calc ∑ b ∈ T, ∑ a ∈ T, ∑ σ,
              linkFactor g α γ h (a - b) / 4 *
                ∫ x, (number h b x - number h a x) ^ 2 * ‖ψ.val σ x‖ ^ 2
          = ∑ b ∈ T, ∑ σ, ∑ a ∈ T,
              linkFactor g α γ h (a - b) / 4 *
                ∫ x, (number h b x - number h a x) ^ 2 * ‖ψ.val σ x‖ ^ 2 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ σ, ∑ b ∈ T, ∑ a ∈ T,
              linkFactor g α γ h (a - b) / 4 *
                ∫ x, (number h b x - number h a x) ^ 2 * ‖ψ.val σ x‖ ^ 2 :=
            Finset.sum_comm
  rw [h1]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hi1 b : Integrable (fun x => Wide.localCost (h ^ d) c r (number h b x) * ‖ψ.val σ x‖ ^ 2) :=
    Tensor.integrable_bm ψ (bm_localCost (h ^ d) c r h b) σ
  have hi2 b a : Integrable (fun x =>
      linkFactor g α γ h (a - b) / 4 * ((number h b x - number h a x) ^ 2 * ‖ψ.val σ x‖ ^ 2)) :=
    (Tensor.integrable_bm ψ (bm_gap h b a) σ).const_mul _
  simp_rw [← integral_const_mul, ← integral_finsetSum T fun a _ => hi2 _ a]
  rw [← integral_finsetSum T fun b _ => hi1 b,
    ← integral_finsetSum T fun b _ => integrable_finsetSum T fun a _ => hi2 b a,
    ← integral_add (integrable_finsetSum T fun b _ => hi1 b)
      (integrable_finsetSum T fun b _ => integrable_finsetSum T fun a _ => hi2 b a)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  have hz := zPay_sum_eq (α := α) (γ := γ) (r := r) (c := c) g hh T x
  have h2 : (∑ b ∈ T, Wide.localCost (h ^ d) c r (number h b x) * ‖ψ.val σ x‖ ^ 2) +
      ∑ b ∈ T, ∑ a ∈ T, linkFactor g α γ h (a - b) / 4 *
        ((number h b x - number h a x) ^ 2 * ‖ψ.val σ x‖ ^ 2) =
      ((∑ b ∈ T, Wide.localCost (h ^ d) c r (number h b x)) +
        ∑ b ∈ T, ∑ a ∈ T, linkFactor g α γ h (a - b) / 4 *
          (number h b x - number h a x) ^ 2) * ‖ψ.val σ x‖ ^ 2 := by
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [h2, ← hz, mul_assoc]

end JointMean

/-! ## Proof of OccupationProblem -/

lemma board_sub_cube (d t : ℕ) : board d t ⊆ cube 0 t := by
  intro b hb
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hb
  refine mem_cube.mpr fun i => ?_
  simp only [Pi.zero_apply, zero_sub, abs_neg, index]
  have hlt : (c i).val < t := (c i).isLt
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hlt.le

set_option maxHeartbeats 600000 in
theorem occupation_problem {g : Gas d} {α μ r : ℝ} (data : SelfBoundData g α μ r) :
    OccupationProblem g α r := by
  have hα : 0 < α := data.strength
  have hd2 : 2 ≤ d := g.dim
  have hd0 : 0 < d := by omega
  have hd1 : 1 ≤ d := by omega
  have had := ground_reference g data.temp
  obtain ⟨_, hr, -, -⟩ := scalarBasic _ _ had _ _ _ _ data.nondegenerate.toKinkWith
  obtain ⟨t_box, ht_box_pos, _, b_cn, hb_cn_pos, hpatch_raw⟩ := lower_patch g hα
  set Cap : ℝ := Glue.cap d 0
  have hCap_pos : 0 < Cap := Glue.cap_pos d 0
  set t_q : ℝ := min t_box ((r / 16) * t_box / (8 * (d : ℝ) * Cap))
  have htq_pos : 0 < t_q := lt_min ht_box_pos (by positivity)
  have htq_le_box : t_q ≤ t_box := min_le_left _ _
  have htq_lip : 2 * (d : ℝ) * Cap * (t_q / t_box) ≤ (r / 16) / 4 := by
    have h1 : t_q ≤ (r / 16) * t_box / (8 * (d : ℝ) * Cap) := min_le_right _ _
    have h2 : t_q / t_box ≤ (r / 16) / (8 * (d : ℝ) * Cap) := by
      rw [div_le_iff₀ ht_box_pos]
      calc t_q ≤ (r / 16) * t_box / (8 * (d : ℝ) * Cap) := h1
        _ = (r / 16) / (8 * (d : ℝ) * Cap) * t_box := by ring
    calc 2 * (d : ℝ) * Cap * (t_q / t_box)
        ≤ 2 * (d : ℝ) * Cap * ((r / 16) / (8 * (d : ℝ) * Cap)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (r / 16) / 4 := by
          have hdne : (d : ℝ) ≠ 0 := by positivity
          field_simp [hdne, hCap_pos.ne']
          ring
  intro B hB c₀ hc₀ c hc
  set a_cut : ℝ := aShell r c b_cn Cap / 2
  set b_cut : ℝ := bDeep d r c b_cn t_q / aShell r c b_cn Cap
  set C_tot : ℝ := (Cap + r) ^ 2
  set β_cut : ℝ := α / 2
  have ha_shell := aShell_pos hr hc hb_cn_pos hCap_pos.le
  have hb_deep := bDeep_pos d hr hc hb_cn_pos htq_pos
  have ha_cut : 0 < a_cut := by unfold a_cut; positivity
  have hb_cut : 0 < b_cut := by unfold b_cut; positivity
  have hC_tot : 0 < C_tot := by unfold C_tot; positivity
  have hβ_cut : 0 < β_cut := by unfold β_cut; positivity
  obtain ⟨m, hm1, A_cut, hA_cut, hchoose⟩ := choose_cut d ha_cut hb_cut hC_tot hβ_cut
  refine ⟨A_cut / 2, by positivity, ?_⟩
  intro η hη
  have hcd_pos := cDrop_pos hr hc hb_cn_pos hCap_pos
  have hcd0_pos := cDrop_pos hr hc₀ hb_cn_pos hCap_pos
  have hb_deep0 := bDeep_pos d hr hc₀ hb_cn_pos htq_pos
  have hcH0 := cHigh_pos hr hc₀ hb_cn_pos hCap_pos.le
  set ε : ℝ := min (1 / (6 * cDrop r c b_cn Cap)) (A_cut / (3 * Cap))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_drop : 3 * ε * cDrop r c b_cn Cap ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (6 * cDrop r c b_cn Cap) := min_le_left _ _
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3))
      hcd_pos.le
    refine this.trans_eq ?_
    field_simp [hcd_pos.ne']
    ring
  have hε_A : 3 * ε * Cap ≤ A_cut := by
    have h1 : ε ≤ A_cut / (3 * Cap) := min_le_right _ _
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3))
      hCap_pos.le
    refine this.trans_eq ?_
    field_simp [hCap_pos.ne']
  set C_drop_tot : ℝ := cDrop r c₀ b_cn Cap + Cap * ((m : ℝ) ^ d / bDeep d r c₀ b_cn t_q)
  have hC_drop_tot : 0 < C_drop_tot := by unfold C_drop_tot; positivity
  set C_var0 : ℝ := 2 * cHigh r c₀ b_cn Cap
  have hC_var0 : 0 < C_var0 := by unfold C_var0; positivity
  set ξ : ℝ := min (1 / (2 * C_drop_tot)) (η ^ 2 / (4 * Cap * C_var0))
  have hξ_pos : 0 < ξ := lt_min (by positivity) (by positivity)
  have hξ_drop : C_drop_tot * ξ ≤ 1 / 2 := by
    have h1 : ξ ≤ 1 / (2 * C_drop_tot) := min_le_left _ _
    refine (mul_le_mul_of_nonneg_left h1 hC_drop_tot.le).trans_eq ?_
    field_simp [hC_drop_tot.ne']
  have hξ_var : C_var0 * (2 * Cap) * ξ ≤ η ^ 2 / 2 := by
    have h1 : ξ ≤ η ^ 2 / (4 * Cap * C_var0) := min_le_right _ _
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    field_simp [hCap_pos.ne', hC_var0.ne']
    ring
  refine ⟨ε, hε_pos, ξ, hξ_pos, ?_⟩
  intro δ₀ hδ₀
  set δ : ℝ :=
    min δ₀ (min (min (t_box / 2) (1 / 2)) (min (t_q / 2) (r * t_box / (8 * (d : ℝ) * Cap))))
  have hδ_pos : 0 < δ := by
    unfold δ
    refine lt_min hδ₀ (lt_min (lt_min (by positivity) (by norm_num))
      (lt_min (by positivity) (by positivity)))
  have hδ_le0 : δ ≤ δ₀ := min_le_left _ _
  have hδ_patch : δ ≤ min (t_box / 2) (1 / 2) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := (hδ_patch.trans (min_le_right _ _)).trans (by norm_num)
  have hδ_tq : δ ≤ t_q / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ_lip1 : δ ≤ r * t_box / (8 * (d : ℝ) * Cap) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  set J : ℕ := ⌊t_box / δ⌋₊
  set q : ℕ := ⌊t_q / δ⌋₊
  obtain ⟨hJ1, hJD0, hJ2, hpatch⟩ := hpatch_raw δ hδ_pos hδ_patch
  have hq1 : 1 ≤ q := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hδ_pos).mpr (by linarith))
  have hqJ : q ≤ J := Nat.floor_mono (div_le_div_of_nonneg_right htq_le_box hδ_pos.le)
  have hq_mul : (q : ℝ) * δ ≤ t_q := (le_div_iff₀ hδ_pos).mp (Nat.floor_le (by positivity))
  have hq_gt : t_q < ((q : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one _)
  have hq2 : t_q ≤ (2 * (q : ℝ) + 1) * δ := by nlinarith
  set R : ℕ := (3 * m + 7) * D0 δ
  set θ : ℝ := η ^ 2 / (8 * (Cap + r) ^ 2 * Cap / r)
  have hθ_pos : 0 < θ := by unfold θ; positivity
  have hθ_var : (Cap + r) ^ 2 * θ * (2 / r) * (2 * Cap) = η ^ 2 / 2 := by
    unfold θ
    have hcr : (Cap + r) ^ 2 ≠ 0 := by positivity
    field_simp [hcr, hCap_pos.ne', hr.ne']
    ring
  set H : ℝ := max 5 (16 * cellPrice d 0 / (r / 16) + 1)
  have hH_pos : 0 < H := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨δ, hδ_pos, hδ_le0, R, θ, hθ_pos, 1 / (r / 16), by positivity, 1, one_pos, H, hH_pos, ?_⟩
  intro γ h hg hH hγh n _hn L hL ψ hp hsmall
  have hh5 : 5 ≤ h := (le_max_left _ _).trans hH
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  have hhd_pos : 0 < h ^ d := pow_pos hh0 d
  have hacc : (1 / (r / 16)) * (cellPrice d 0 / h) ≤ 1 / 16 := by
    have h1 : 16 * cellPrice d 0 / (r / 16) + 1 ≤ h := (le_max_right _ _).trans hH
    have h2 : 16 * cellPrice d 0 / (r / 16) ≤ h := by linarith
    have hζ : 0 < r / 16 := by positivity
    have h3 : 16 * cellPrice d 0 ≤ h * (r / 16) := (div_le_iff₀ hζ).mp h2
    calc (1 / (r / 16)) * (cellPrice d 0 / h) = cellPrice d 0 / (h * (r / 16)) := by ring
      _ ≤ 1 / 16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set t_board : ℕ := ⌈L / h⌉₊ + 1
  set B₀ : Finset (Site d) := board d t_board
  have hcube_sub_B₀ : QuantumVDW.cube d L ⊆ region h B₀ := by
    refine Corridor.inside_board hh0 ?_
    have hc : L / h ≤ (⌈L / h⌉₊ : ℝ) := Nat.le_ceil _
    have h1 : L ≤ (⌈L / h⌉₊ : ℝ) * h := (div_le_iff₀ hh0).mp hc
    unfold t_board
    push_cast
    linarith
  set P := sensorMatrix B₀ J hr
  refine ⟨P, ?_⟩
  intro j hhid_le
  set M := P.field hB h n
  set K_sens : ℕ := t_board + J
  set B_sens : Finset (Site d) := cube 0 K_sens
  have hB₀_sub_Bsens : B₀ ⊆ B_sens :=
    (board_sub_cube d t_board).trans fun b hb =>
      mem_cube.mpr ((mem_cube.mp hb).mono (by omega))
  have hloc_sub : ∀ s, M.loc s ∈ B_sens := by
    intro s
    have hs : M.loc s ∈ expandFin J B₀ := (sensorMatrix_mem_loc B₀ J hr (M.loc s)).mp ⟨s, rfl⟩
    obtain ⟨b, hb, hbs⟩ := mem_expandFin.mp hs
    have hb0 : Near t_board 0 b := mem_cube.mp (board_sub_cube d t_board hb)
    exact mem_cube.mpr (hb0.trans hbs)
  set T_full : Finset (Site d) := expandFin (2 * R + 4 * D0 δ + 1) B_sens
  have hB₀_sub_T : B₀ ⊆ T_full := hB₀_sub_Bsens.trans (subset_expandFin _ _)
  have hcube_sub_T : QuantumVDW.cube d L ⊆ region h T_full :=
    hcube_sub_B₀.trans fun y hy => by
      rw [mem_region hh0] at hy ⊢; exact hB₀_sub_T hy
  have hdisc0 : Corridor.discard g α γ h r c₀ ψ T_full ≤ ξ * n := hsmall T_full hcube_sub_T
  have hband_sub_T : ∀ S ⊆ B_sens, band (D0 δ) (3 * m + 2) S ⊆ T_full := by
    intro S hS b hb
    obtain ⟨u, hu, hub⟩ := mem_expandFin.mp hb
    have hle : (3 * m + 2) * D0 δ ≤ 2 * R + 4 * D0 δ + 1 :=
      (Nat.mul_le_mul_right (D0 δ) (by omega : 3 * m + 2 ≤ 3 * m + 7)).trans (by omega)
    exact mem_expandFin.mpr ⟨u, hS hu, hub.mono hle⟩
  have hB₀_hull : ∀ b ∈ B₀, cube b (2 * D0 δ) ⊆ T_full := by
    intro b hb w hw
    exact mem_expandFin.mpr ⟨b, hB₀_sub_Bsens hb, (mem_cube.mp hw).mono (by omega)⟩
  have hU_hull : ∀ s ∈ expandFin J B₀, ∀ w, Near (2 * R + 1) s w → cube w (3 * D0 δ) ⊆ T_full := by
    intro s hs w hsw y hy
    obtain ⟨b, hb, hbs⟩ := mem_expandFin.mp hs
    have hs_sens : s ∈ B_sens := by
      have hb0 : Near t_board 0 b := mem_cube.mp (board_sub_cube d t_board hb)
      exact mem_cube.mpr (hb0.trans hbs)
    exact mem_expandFin.mpr ⟨s, hs_sens, (hsw.trans (mem_cube.mp hy)).mono (by omega)⟩
  -- Build the outcome space Z = Fin count indexing subsets of B_sens
  classical
  let Ztype := ↥(B_sens.powerset)
  let eZ := Fintype.equivFin Ztype
  let count := Fintype.card Ztype
  let insideOf (lbl : Fin P.sensors → Fin 2) : Finset (Site d) :=
    B_sens.filter fun b => b ∉ visible (wall M.loc R lbl) (scale R ^ j)
  let read (lbl : Fin P.sensors → Fin 2) : Fin count :=
    eZ ⟨insideOf lbl, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  let S_of (z : Fin count) : Finset (Site d) := (eZ.symm z).val
  have hS_sub (z : Fin count) : S_of z ⊆ B_sens := Finset.mem_powerset.mp (eZ.symm z).property
  have hS_read (lbl : Fin P.sensors → Fin 2) : S_of (read lbl) = insideOf lbl := by
    simp [S_of, read]
  have hIns_iff (lbl : Fin P.sensors → Fin 2) (s : Site d) :
      s ∈ S_of (read lbl) ↔ s ∉ visible (wall M.loc R lbl) (scale R ^ j) := by
    rw [hS_read]
    simp only [insideOf, Finset.mem_filter]
    exact ⟨And.right, fun hn => ⟨by
      by_contra hout
      exact hn (outside_box_visible hd0 hloc_sub lbl hout), hn⟩⟩
  have hreads : Reads M.loc R j read := by
    intro g₁ g₂ heq
    simp only [read, insideOf, heq]
  -- Pointwise bounds helper for any separated x in cube d L and lbl with positive prob
  have hu_cap {x : Position d n} (hx : separated x) (y : Site d) :
      number h y x / h ^ d ≤ Cap := by
    have h1 := number_cap hh0 y hx
    have h2 : cellCount d h ≤ Cap * h ^ d := by
      have := Glue.cells_cap hh1 d 0
      simpa [Cap] using this
    exact (div_le_iff₀ hhd_pos).mpr (h1.trans h2)
  have hlip1_of {x : Position d n} (hx : separated x) :
      ∀ a b, Near 1 a b →
        |boxAvg J (fun y => number h y x / h ^ d) a -
          boxAvg J (fun y => number h y x / h ^ d) b| ≤ r / 4 := by
    intro a b hab
    have h1 := boxAvg_lip hd1 (fun y => div_nonneg (Nat.cast_nonneg _) hhd_pos.le)
      (hu_cap hx) hCap_pos.le hab hJ1
    refine h1.trans ?_
    have hJpos : (0 : ℝ) < 2 * (J : ℝ) + 1 := by positivity
    have hinv : t_box / δ ≤ 2 * (J : ℝ) + 1 := (div_le_iff₀ hδ_pos).mpr hJ2
    calc 2 * (d : ℝ) * (1 : ℕ) * Cap / (2 * (J : ℝ) + 1)
        ≤ 2 * (d : ℝ) * Cap / (t_box / δ) := by
          simp only [Nat.cast_one, mul_one]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hinv
      _ = 2 * (d : ℝ) * Cap * δ / t_box := by field_simp [hδ_pos.ne', ht_box_pos.ne']
      _ ≤ 2 * (d : ℝ) * Cap * (r * t_box / (8 * (d : ℝ) * Cap)) / t_box := by
          gcongr
      _ = r / 4 := by
          have hdne : (d : ℝ) ≠ 0 := by positivity
          field_simp [hdne, hCap_pos.ne', ht_box_pos.ne']
          ring
  have hlipq_of {x : Position d n} (hx : separated x) :
      ∀ a b, Near q a b →
        |boxAvg J (fun y => number h y x / h ^ d) a -
          boxAvg J (fun y => number h y x / h ^ d) b| ≤ (r / 16) / 4 := by
    intro a b hab
    have h1 := boxAvg_lip hd1 (fun y => div_nonneg (Nat.cast_nonneg _) hhd_pos.le)
      (hu_cap hx) hCap_pos.le hab hqJ
    refine h1.trans ?_
    have hinv : t_box / δ ≤ 2 * (J : ℝ) + 1 := (div_le_iff₀ hδ_pos).mpr hJ2
    have hq_div : (q : ℝ) ≤ t_q / δ := (le_div_iff₀ hδ_pos).mpr hq_mul
    calc 2 * (d : ℝ) * (q : ℝ) * Cap / (2 * (J : ℝ) + 1)
        ≤ 2 * (d : ℝ) * (t_q / δ) * Cap / (t_box / δ) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) hinv
          gcongr
      _ = 2 * (d : ℝ) * Cap * (t_q / t_box) := by field_simp [hδ_pos.ne']
      _ ≤ (r / 16) / 4 := htq_lip
  -- Define aggregate quantities for WallLayer.choose_cut
  set W : ℝ := M.areaAt hp R (j + 1)
  have hW_nn : 0 ≤ W := by
    unfold W Field.areaAt area
    exact (M.law hp).nonnegative fun a => by simp [Walls.count]
  let vFn (l : ℕ) : ℝ :=
    (1 / h ^ (2 * d)) * ∑ z : Fin count, ∑ b ∈ expLayer (D0 δ) m l (S_of z),
      M.deviation read ψ h (r * h ^ d) z b
  let gainFn (i : ℕ) : ℝ :=
    (1 / (2 * h ^ d)) *
      ((∑ z : Fin count, ∑ b ∈ dropLayer (D0 δ) m i (S_of z) T_full,
          M.localPrice read ψ h c r z b) +
        ∑ z : Fin count, ∑ b ∈ dropLayer (D0 δ) m i (S_of z) T_full,
          ∑ a ∈ dropLayer (D0 δ) m i (S_of z) T_full,
            linkFactor g α γ h (a - b) / 4 * M.gap read ψ h z b a)
  let lossFn (i : ℕ) : ℝ :=
    (1 / h ^ d) * ∑ z : Fin count,
      flux g α γ h (keepLayer (D0 δ) m i (S_of z)) (M.deviation read ψ h (r * h ^ d) z) / 2
  -- Express vFn, gainFn, lossFn as jointMeans
  have hv_eq (l : ℕ) : vFn l = jointMean M ψ (fun lbl x =>
      ∑ b ∈ expLayer (D0 δ) m l (S_of (read lbl)), (number h b x / h ^ d - r) ^ 2) := by
    have hΦ (z : Fin count) : BM (fun x : Position d n => ∑ b ∈ expLayer (D0 δ) m l (S_of z),
        (number h b x - r * h ^ d) ^ 2) :=
      BM.sum _ fun b _ => bm_deviation h (r * h ^ d) b
    have hsum : ∑ z : Fin count, ∑ b ∈ expLayer (D0 δ) m l (S_of z),
        M.deviation read ψ h (r * h ^ d) z b =
        ∑ z : Fin count, M.raw read ψ z (fun x =>
          ∑ b ∈ expLayer (D0 δ) m l (S_of z), (number h b x - r * h ^ d) ^ 2) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      unfold Field.deviation Field.raw meanPotential
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hi b : Integrable (fun x =>
          Measurement.partitionProb label read (M.value x) z *
            (number h b x - r * h ^ d) ^ 2 * ‖ψ.val σ x‖ ^ 2) :=
        Tensor.integrable_bm ψ ((M.prob_bound read z).mul (bm_deviation h (r * h ^ d) b)) σ
      rw [← integral_finsetSum _ fun b _ => hi b]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      rw [← Finset.sum_mul, Finset.mul_sum]
    unfold vFn
    rw [hsum, sum_raw_eq_jointMean M read ψ hΦ, ← jointMean_const_mul]
    congr 1
    funext lbl x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h2 : h ^ (2 * d) = (h ^ d) ^ 2 := by rw [two_mul, pow_add, sq]
    rw [h2]
    field_simp [hhd_pos.ne']
  have hgain_eq (i : ℕ) : gainFn i = jointMean M ψ (fun lbl x =>
      (1 / 2 : ℝ) * ∑ b ∈ dropLayer (D0 δ) m i (S_of (read lbl)) T_full,
        zPay g α γ h r c (dropLayer (D0 δ) m i (S_of (read lbl)) T_full)
          (fun y => number h y x / h ^ d) b) := by
    have h1 : (∑ z : Fin count, ∑ b ∈ dropLayer (D0 δ) m i (S_of z) T_full,
          M.localPrice read ψ h c r z b) +
        ∑ z : Fin count, ∑ b ∈ dropLayer (D0 δ) m i (S_of z) T_full,
          ∑ a ∈ dropLayer (D0 δ) m i (S_of z) T_full,
            linkFactor g α γ h (a - b) / 4 * M.gap read ψ h z b a =
        ∑ z : Fin count, M.raw read ψ z (fun x =>
          h ^ d * ∑ b ∈ dropLayer (D0 δ) m i (S_of z) T_full,
            zPay g α γ h r c (dropLayer (D0 δ) m i (S_of z) T_full)
              (fun y => number h y x / h ^ d) b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      set T := dropLayer (D0 δ) m i (S_of z) T_full
      unfold Field.localPrice Field.gap Field.raw meanPotential
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm (s := T)]
      have hswap : ∑ b ∈ T, ∑ a ∈ T, ∑ σ,
          linkFactor g α γ h (a - b) / 4 * ∫ x,
            Measurement.partitionProb label read (M.value x) z *
              (number h b x - number h a x) ^ 2 * ‖ψ.val σ x‖ ^ 2 =
          ∑ σ, ∑ b ∈ T, ∑ a ∈ T,
            linkFactor g α γ h (a - b) / 4 * ∫ x,
              Measurement.partitionProb label read (M.value x) z *
                (number h b x - number h a x) ^ 2 * ‖ψ.val σ x‖ ^ 2 := by
        calc ∑ b ∈ T, ∑ a ∈ T, ∑ σ,
              linkFactor g α γ h (a - b) / 4 * ∫ x,
                Measurement.partitionProb label read (M.value x) z *
                  (number h b x - number h a x) ^ 2 * ‖ψ.val σ x‖ ^ 2
            = ∑ b ∈ T, ∑ σ, ∑ a ∈ T,
              linkFactor g α γ h (a - b) / 4 * ∫ x,
                Measurement.partitionProb label read (M.value x) z *
                  (number h b x - number h a x) ^ 2 * ‖ψ.val σ x‖ ^ 2 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hi1 b : Integrable (fun x =>
          Measurement.partitionProb label read (M.value x) z *
            Wide.localCost (h ^ d) c r (number h b x) * ‖ψ.val σ x‖ ^ 2) :=
        Tensor.integrable_bm ψ ((M.prob_bound read z).mul (bm_localCost (h ^ d) c r h b)) σ
      have hi2 b a : Integrable (fun x =>
          linkFactor g α γ h (a - b) / 4 *
            (Measurement.partitionProb label read (M.value x) z *
              (number h b x - number h a x) ^ 2 * ‖ψ.val σ x‖ ^ 2)) :=
        (Tensor.integrable_bm ψ ((M.prob_bound read z).mul (bm_gap h b a)) σ).const_mul _
      simp_rw [← integral_const_mul, ← integral_finsetSum T fun a _ => hi2 _ a]
      rw [← integral_finsetSum T fun b _ => hi1 b,
        ← integral_finsetSum T fun b _ => integrable_finsetSum T fun a _ => hi2 b a,
        ← integral_add (integrable_finsetSum T fun b _ => hi1 b)
          (integrable_finsetSum T fun b _ => integrable_finsetSum T fun a _ => hi2 b a)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      have hz := zPay_sum_eq (α := α) (γ := γ) (r := r) (c := c) g hh0 T x
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      calc _ = ((∑ b ∈ T, Wide.localCost (h ^ d) c r (number h b x)) +
              ∑ b ∈ T, ∑ a ∈ T, linkFactor g α γ h (a - b) / 4 *
                (number h b x - number h a x) ^ 2) *
              (Measurement.partitionProb label read (M.value x) z * ‖ψ.val σ x‖ ^ 2) := by
            rw [add_mul, Finset.sum_mul, Finset.sum_mul]
            congr 1
            · exact Finset.sum_congr rfl fun b _ => by ring
            · refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ => by ring
        _ = (h ^ d * ∑ b ∈ T, zPay g α γ h r c T (fun y => number h y x / h ^ d) b) *
              (Measurement.partitionProb label read (M.value x) z * ‖ψ.val σ x‖ ^ 2) := by rw [hz]
        _ = _ := by ring
    unfold gainFn
    rw [h1, sum_raw_eq_jointMean M read ψ (fun z =>
        (BM.const _).mul (BM.sum _ fun b _ => bm_zPay g α γ h r c _ b)),
      ← jointMean_const_mul]
    congr 1
    funext lbl x
    field_simp [hhd_pos.ne']
  -- Check the 4 conditions of WallLayer.choose_cut
  have hv_nn (l : ℕ) : 0 ≤ vFn l := by
    unfold vFn
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun b _ => ?_)
    unfold Field.deviation Field.raw meanPotential
    exact Finset.sum_nonneg fun σ _ => integral_nonneg fun x =>
      mul_nonneg (mul_nonneg (prob_nn read _ _) (sq_nonneg _)) (sq_nonneg _)
  have hW_eq : W = jointMean M ψ (fun lbl x =>
      ((active (wall M.loc R lbl) (M.occupied (M.positive x)) R (scale R ^ j)).card : ℝ)) := by
    rw [show W = M.areaAt hp R (j + 1) from rfl, areaAt_eq_jointMean]
    rfl
  have hbm_W (lbl : Fin P.sensors → Fin 2) :
      BM (fun x => ((active (wall M.loc R lbl) (M.occupied (M.positive x)) R (scale R ^ j)).card : ℝ)) :=
    bm_of_positive M
      (H := fun S _ => ((active (wall M.loc R lbl) (M.occupied S) R (scale R ^ j)).card : ℝ))
      fun _ => BM.const _
  have hv_sum_le : ∑ l ∈ Finset.range m, vFn l ≤ C_tot * W := by
    simp_rw [hv_eq]
    rw [← jointMean_sum M ψ (Finset.range m) (fun l _ lbl =>
          BM.sum _ fun b _ => by
            have := ((number_bm (n := n) h b).mul (BM.const (h ^ d)⁻¹)).sub (BM.const r)
            simpa only [div_eq_mul_inv, sq] using this.mul this),
      hW_eq, ← jointMean_const_mul]
    refine jointMean_mono_ae M hp
      (fun lbl => BM.sum _ fun l _ => BM.sum _ fun b _ => by
        have := ((number_bm (n := n) h b).mul (BM.const (h ^ d)⁻¹)).sub (BM.const r)
        simpa only [div_eq_mul_inv, sq] using this.mul this)
      (fun lbl => (BM.const _).mul (hbm_W lbl)) ?_
    intro x hx_sep hx_in lbl hprob
    have hprops := sensor_label_props hB hd2 hh5 hr B₀ J hacc hx_sep
      (fun k => hcube_sub_B₀ (hx_in k)) hprob
    exact pointwise_total_dev hr (fun y => div_nonneg (Nat.cast_nonneg _) hhd_pos.le)
      (hu_cap hx_sep) (fun s hnz => (hprops.2.2.1 s hnz).1) (hIns_iff lbl)
  have hgain_ge (i : ℕ) (hi : i < m) :
      a_cut * (b_cut / (m : ℝ) ^ d * W + ∑ l ∈ Finset.range i, vFn l) ≤ gainFn i := by
    simp_rw [hv_eq]
    rw [hgain_eq i, hW_eq, ← jointMean_sum M ψ (Finset.range i) (fun l _ lbl =>
          BM.sum _ fun b _ => by
            have := ((number_bm (n := n) h b).mul (BM.const (h ^ d)⁻¹)).sub (BM.const r)
            simpa only [div_eq_mul_inv, sq] using this.mul this),
      ← jointMean_const_mul, ← jointMean_add M ψ
        (fun lbl => (BM.const _).mul (hbm_W lbl))
        (fun lbl => BM.sum _ fun l _ => BM.sum _ fun b _ => by
          have := ((number_bm (n := n) h b).mul (BM.const (h ^ d)⁻¹)).sub (BM.const r)
          simpa only [div_eq_mul_inv, sq] using this.mul this),
      ← jointMean_const_mul]
    refine jointMean_mono_ae M hp
      (fun lbl => (BM.const _).mul (((BM.const _).mul (hbm_W lbl)).add
        (BM.sum _ fun l _ => BM.sum _ fun b _ => by
          have := ((number_bm (n := n) h b).mul (BM.const (h ^ d)⁻¹)).sub (BM.const r)
          simpa only [div_eq_mul_inv, sq] using this.mul this)))
      (fun lbl => (BM.const _).mul (BM.sum _ fun b _ => bm_zPay g α γ h r c _ b)) ?_
    intro x hx_sep hx_in lbl hprob
    have hprops := sensor_label_props hB hd2 hh5 hr B₀ J hacc hx_sep
      (fun k => hcube_sub_B₀ (hx_in k)) hprob
    set Ins := S_of (read lbl)
    set Drop := dropLayer (D0 δ) m i Ins T_full
    set u := fun y => number h y x / h ^ d
    have hu0 : ∀ y, 0 ≤ u y := fun y => div_nonneg (Nat.cast_nonneg _) hhd_pos.le
    have hznn : ∀ y, 0 ≤ zPay g α γ h r c Drop u y := fun y => zPay_nonneg hα hg hh0 hc.le hu0 y
    have hdeep := deep_wall_charge hα hg hh0 hδ_pos hδ1 hr hc hb_cn_pos htq_pos hm1 hqJ hJD0 hq2
      hu0 (hlip1_of hx_sep) (hlipq_of hx_sep) hprops.1 hprops.2.1 hprops.2.2.2.1 (hIns_iff lbl)
      (deepPay_sub_dropLayer (i := i))
      (fun s hs w hsw => hU_hull s ((sensorMatrix_mem_loc B₀ J hr s).mp (by
        obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hs; exact ⟨idx, rfl⟩)) w hsw)
      (hpatch γ h hg hh0 hγh)
    have hshells (l : ℕ) (hl : l ∈ Finset.range i) :
        aShell r c b_cn Cap * ∑ b ∈ expLayer (D0 δ) m l Ins, (u b - r) ^ 2 ≤
          ∑ y ∈ stripLayer (D0 δ) m l Ins, zPay g α γ h r c Drop u y :=
      pointwise_shell_charge hα hg hh0 hr hc hb_cn_pos hCap_pos.le hJD0 (Finset.mem_range.mp hl) hi
        hu0 (hu_cap hx_sep) (fun s hnz => (hprops.2.2.1 s hnz).2) (hIns_iff lbl)
        (hband_sub_T Ins (hS_sub (read lbl))) (hpatch γ h hg hh0 hγh)
    have hdisj : Set.PairwiseDisjoint (Finset.range i : Set ℕ)
        fun l => stripLayer (D0 δ) m l Ins := fun l₁ hl₁ l₂ hl₂ hne =>
      stripLayer_disjoint ((Finset.mem_range.mp hl₁).trans hi)
        ((Finset.mem_range.mp hl₂).trans hi) hne
    have hunion_disj : Disjoint ((Finset.range i).biUnion fun l => stripLayer (D0 δ) m l Ins)
        (deepPay (D0 δ) m Ins T_full) :=
      Finset.disjoint_left.mpr fun b hb1 hb2 => by
        obtain ⟨l, _, hbl⟩ := Finset.mem_biUnion.mp hb1
        exact Finset.disjoint_left.mp (stripLayer_disjoint_deepPay _ _ _ _ _) hbl hb2
    have hunion_sub : ((Finset.range i).biUnion fun l => stripLayer (D0 δ) m l Ins) ∪
        deepPay (D0 δ) m Ins T_full ⊆ Drop :=
      Finset.union_subset (Finset.biUnion_subset.mpr fun l hl =>
        stripLayer_sub_dropLayer (Finset.mem_range.mp hl) hi
          ((band_mono (D0 δ) (by omega) Ins).trans (hband_sub_T Ins (hS_sub (read lbl)))))
        deepPay_sub_dropLayer
    have hsum_drop : (∑ l ∈ Finset.range i, ∑ y ∈ stripLayer (D0 δ) m l Ins, zPay g α γ h r c Drop u y) +
        (∑ y ∈ deepPay (D0 δ) m Ins T_full, zPay g α γ h r c Drop u y) ≤
        ∑ y ∈ Drop, zPay g α γ h r c Drop u y := by
      rw [← Finset.sum_biUnion hdisj, ← Finset.sum_union hunion_disj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hunion_sub fun y _ _ => hznn y
    have hsum_shells := Finset.sum_le_sum hshells
    rw [← Finset.mul_sum] at hsum_shells
    have halg : a_cut * (b_cut / (m : ℝ) ^ d *
        ((active (wall M.loc R lbl) (M.occupied (M.positive x)) R (scale R ^ j)).card : ℝ) +
        ∑ l ∈ Finset.range i, ∑ b ∈ expLayer (D0 δ) m l Ins, (u b - r) ^ 2) =
        (1 / 2 : ℝ) * (bDeep d r c b_cn t_q / (m : ℝ) ^ d *
          ((active (wall M.loc R lbl) (M.occupied (M.positive x)) R (scale R ^ j)).card : ℝ) +
          aShell r c b_cn Cap * ∑ l ∈ Finset.range i, ∑ b ∈ expLayer (D0 δ) m l Ins, (u b - r) ^ 2) := by
      unfold a_cut b_cut
      field_simp [ha_shell.ne']
    rw [halg]
    linarith
  have hloss_le (i : ℕ) (hi : i < m) : lossFn i ≤ β_cut * vFn i := by
    unfold lossFn vFn β_cut
    have hsum_z : ∑ z : Fin count,
        flux g α γ h (keepLayer (D0 δ) m i (S_of z)) (M.deviation read ψ h (r * h ^ d) z) / 2 ≤
        (α / (2 * h ^ d)) * ∑ z : Fin count, ∑ b ∈ expLayer (D0 δ) m i (S_of z),
          M.deviation read ψ h (r * h ^ d) z b := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      unfold flux expose
      have hdev_nn b : 0 ≤ M.deviation read ψ h (r * h ^ d) z b := by
        unfold Field.deviation Field.raw meanPotential
        exact Finset.sum_nonneg fun σ _ => integral_nonneg fun x =>
          mul_nonneg (mul_nonneg (prob_nn read _ _) (sq_nonneg _)) (sq_nonneg _)
      have h1 : ∑ k ∈ radiusSet d (reach γ h), linkFactor g α γ h k *
          ∑ b ∈ keepLayer (D0 δ) m i (S_of z),
            (if b + k ∉ keepLayer (D0 δ) m i (S_of z) then M.deviation read ψ h (r * h ^ d) z b else 0) ≤
          ∑ k ∈ radiusSet d (reach γ h), linkFactor g α γ h k *
            ∑ b ∈ expLayer (D0 δ) m i (S_of z), M.deviation read ψ h (r * h ^ d) z b := by
        refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (factors g hα hg hh0 k).1
        have hkD0 : Near (D0 δ) 0 k := by
          intro l
          have hl := mem_radius.mp hk l
          simp only [Pi.zero_apply, zero_sub, abs_neg]
          refine hl.trans ?_
          have : reach γ h ≤ D0 δ := by unfold reach D0; rw [hγh]; omega
          exact_mod_cast this
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) (fun b _ _ => hdev_nn b)
        obtain ⟨hbK, hbout⟩ := Finset.mem_filter.mp hb
        exact exposed_mem_expLayer hi hbK hkD0 hbout
      rw [← Finset.sum_mul] at h1
      have hsf := Glue.sum_factor g hα hg hh0 (hγh.le.trans hδ1) (radiusSet d (reach γ h))
      have h2 := h1.trans (mul_le_mul_of_nonneg_right hsf
        (Finset.sum_nonneg fun b _ => hdev_nn b))
      linarith [show (α / h ^ d * ∑ b ∈ expLayer (D0 δ) m i (S_of z),
          M.deviation read ψ h (r * h ^ d) z b) / 2 =
          α / (2 * h ^ d) * ∑ b ∈ expLayer (D0 δ) m i (S_of z),
            M.deviation read ψ h (r * h ^ d) z b by ring]
    have h2 : h ^ (2 * d) = h ^ d * h ^ d := by rw [two_mul, pow_add]
    calc (1 / h ^ d) * ∑ z : Fin count,
          flux g α γ h (keepLayer (D0 δ) m i (S_of z)) (M.deviation read ψ h (r * h ^ d) z) / 2
        ≤ (1 / h ^ d) * ((α / (2 * h ^ d)) * ∑ z : Fin count, ∑ b ∈ expLayer (D0 δ) m i (S_of z),
            M.deviation read ψ h (r * h ^ d) z b) :=
          mul_le_mul_of_nonneg_left hsum_z (by positivity)
      _ = α / 2 * ((1 / h ^ (2 * d)) * ∑ z : Fin count, ∑ b ∈ expLayer (D0 δ) m i (S_of z),
            M.deviation read ψ h (r * h ^ d) z b) := by
          rw [h2]; field_simp [hhd_pos.ne']
  obtain ⟨i, hi, hcut⟩ := hchoose W hW_nn vFn gainFn lossFn hv_nn hv_sum_le hgain_ge hloss_le
  -- Construct Q : CutData (Fin P.sensors) d
  let Q : Field.CutData (Fin P.sensors) d := {
    count := count
    read := read
    keep := fun z => keepLayer (D0 δ) m i (S_of z)
    drop := fun z => dropLayer (D0 δ) m i (S_of z) T_full
    wallCount := W }
  have hkeep_sub (z : Fin count) : Q.keep z ⊆ T_full :=
    (band_mono (D0 δ) (by omega) (S_of z)).trans (hband_sub_T (S_of z) (hS_sub z))
  have hunion_T (z : Fin count) : Q.keep z ∪ Q.drop z = T_full :=
    Finset.union_sdiff_of_subset (hkeep_sub z)
  have hdisj_KD (z : Fin count) : Disjoint (Q.keep z) (Q.drop z) := disjoint_sdiff_self_right
  -- Helper: bound W by discard₀
  have hW_disc0 : h ^ d * W ≤ ((m : ℝ) ^ d / bDeep d r c₀ b_cn t_q) *
      Corridor.discard g α γ h r c₀ ψ T_full := by
    have hmean0 : (bDeep d r c₀ b_cn t_q / (m : ℝ) ^ d) * W ≤
        meanPotential ψ (fun x => ∑ y ∈ T_full, zPay g α γ h r c₀ T_full (fun b => number h b x / h ^ d) y) := by
      rw [hW_eq, ← jointMean_const_mul, ← jointMean_of_indep M ψ]
      refine jointMean_mono_ae M hp
        (fun lbl => (BM.const _).mul (hbm_W lbl))
        (fun _ => BM.sum _ fun y _ => bm_zPay g α γ h r c₀ T_full y) ?_
      intro x hx_sep hx_in lbl hprob
      have hprops := sensor_label_props hB hd2 hh5 hr B₀ J hacc hx_sep
        (fun k => hcube_sub_B₀ (hx_in k)) hprob
      set Ins := S_of (read lbl)
      set u := fun y => number h y x / h ^ d
      have hu0 : ∀ y, 0 ≤ u y := fun y => div_nonneg (Nat.cast_nonneg _) hhd_pos.le
      have hdeep0 := deep_wall_charge hα hg hh0 hδ_pos hδ1 hr hc₀ hb_cn_pos htq_pos hm1 hqJ hJD0 hq2
        hu0 (hlip1_of hx_sep) (hlipq_of hx_sep) hprops.1 hprops.2.1 hprops.2.2.2.1 (hIns_iff lbl)
        Finset.sdiff_subset
        (fun s hs w hsw => hU_hull s ((sensorMatrix_mem_loc B₀ J hr s).mp (by
          obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hs; exact ⟨idx, rfl⟩)) w hsw)
        (hpatch γ h hg hh0 hγh)
      exact hdeep0.trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun y _ _ =>
        zPay_nonneg hα hg hh0 hc₀.le hu0 y)
    rw [discard_eq_meanPotential g hh0 ψ T_full]
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ d := by positivity
    calc h ^ d * W
        = ((m : ℝ) ^ d / bDeep d r c₀ b_cn t_q) *
            (h ^ d * ((bDeep d r c₀ b_cn t_q / (m : ℝ) ^ d) * W)) := by
          field_simp [hb_deep0.ne', hm_pos.ne']
      _ ≤ ((m : ℝ) ^ d / bDeep d r c₀ b_cn t_q) *
            (h ^ d * meanPotential ψ (fun x => ∑ y ∈ T_full,
              zPay g α γ h r c₀ T_full (fun b => number h b x / h ^ d) y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmean0 hhd_pos.le) (by positivity)
  -- Helper: sum of particles over any family of Finsets equals jointMean
  have hpart_sum (S : Fin count → Finset (Site d)) :
      ∑ z : Fin count, ∑ b ∈ S z, M.particles read ψ h z b =
        h ^ d * jointMean M ψ (fun lbl x => ∑ b ∈ S (read lbl), number h b x / h ^ d) := by
    have h1 : ∑ z : Fin count, ∑ b ∈ S z, M.particles read ψ h z b =
        ∑ z : Fin count, M.raw read ψ z (fun x => ∑ b ∈ S z, number h b x) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      unfold Field.particles Field.raw meanPotential
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hi b : Integrable (fun x =>
          Measurement.partitionProb label read (M.value x) z * number h b x * ‖ψ.val σ x‖ ^ 2) :=
        Tensor.integrable_bm ψ ((M.prob_bound read z).mul (number_bm h b)) σ
      rw [← integral_finsetSum _ fun b _ => hi b]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      rw [← Finset.sum_mul, Finset.mul_sum]
    rw [h1, sum_raw_eq_jointMean M read ψ (fun z => BM.sum _ fun b _ => number_bm h b),
      ← jointMean_const_mul]
    congr 1
    funext lbl x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by field_simp [hhd_pos.ne']
  -- Total particles = n
  have htotal_part : (∑ z : Fin count, ∑ b ∈ Q.keep z, M.particles read ψ h z b) +
      (∑ z : Fin count, ∑ b ∈ Q.drop z, M.particles read ψ h z b) = (n : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have hsum : ∑ z : Fin count, ((∑ b ∈ Q.keep z, M.particles read ψ h z b) +
        ∑ b ∈ Q.drop z, M.particles read ψ h z b) =
        ∑ b ∈ T_full, population ψ h b := by
      have h1 : ∀ z : Fin count, (∑ b ∈ Q.keep z, M.particles read ψ h z b) +
          ∑ b ∈ Q.drop z, M.particles read ψ h z b = ∑ b ∈ T_full, M.particles read ψ h z b := by
        intro z
        rw [← Finset.sum_union (hdisj_KD z), hunion_T z]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      exact M.raw_sum read ψ (Tensor.integrable_bm ψ (number_bm h b))
    rw [hsum]
    exact Corridor.total_pop hh0 (normalized_mono hp hcube_sub_T)
  -- Drop particles bound (with c₀)
  have hdrop_part0 : ∑ z : Fin count, ∑ b ∈ Q.drop z, M.particles read ψ h z b ≤
      cDrop r c₀ b_cn Cap * Corridor.discard g α γ h r c₀ ψ T_full + Cap * (h ^ d * W) := by
    rw [hpart_sum Q.drop, discard_eq_meanPotential g hh0 ψ T_full, hW_eq]
    have hmean : jointMean M ψ (fun lbl x => ∑ b ∈ Q.drop (read lbl), number h b x / h ^ d) ≤
        cDrop r c₀ b_cn Cap * meanPotential ψ (fun x =>
          ∑ y ∈ T_full, zPay g α γ h r c₀ T_full (fun b => number h b x / h ^ d) y) +
        Cap * jointMean M ψ (fun lbl x =>
          ((active (wall M.loc R lbl) (M.occupied (M.positive x)) R (scale R ^ j)).card : ℝ)) := by
      rw [← jointMean_of_indep M ψ, ← jointMean_const_mul, ← jointMean_const_mul,
        ← jointMean_add M ψ
          (fun _ => (BM.const _).mul (BM.sum _ fun y _ => bm_zPay g α γ h r c₀ T_full y))
          (fun lbl => (BM.const _).mul (hbm_W lbl))]
      refine jointMean_mono_ae M hp
        (fun lbl => BM.sum _ fun b _ => (number_bm h b).mul (BM.const (h ^ d)⁻¹))
        (fun lbl => ((BM.const _).mul (BM.sum _ fun y _ => bm_zPay g α γ h r c₀ T_full y)).add
          ((BM.const _).mul (hbm_W lbl))) ?_
      intro x hx_sep hx_in lbl hprob
      have hprops := sensor_label_props hB hd2 hh5 hr B₀ J hacc hx_sep
        (fun k => hcube_sub_B₀ (hx_in k)) hprob
      exact pointwise_drop_particles hα hg hh0 hr hc₀ hb_cn_pos hCap_pos hJD0 hi
        (fun y => div_nonneg (Nat.cast_nonneg _) hhd_pos.le) (hu_cap hx_sep)
        (fun y hy => by simp [number_zero_of_not_mem hh0 (fun k => hcube_sub_B₀ (hx_in k)) hy])
        (fun s hnz => (hprops.2.2.1 s hnz).1) hprops.2.2.2.2.1 (hIns_iff lbl)
        Finset.sdiff_subset hB₀_hull (hpatch γ h hg hh0 hγh)
    have hmul := mul_le_mul_of_nonneg_left hmean hhd_pos.le
    linarith
  -- Condition 5: retained
  have hretained : (n : ℝ) / 2 ≤ ∑ z : Fin count, ∑ b ∈ Q.keep z, M.particles read ψ h z b := by
    have hdrop_le : ∑ z : Fin count, ∑ b ∈ Q.drop z, M.particles read ψ h z b ≤ (n : ℝ) / 2 := by
      calc ∑ z : Fin count, ∑ b ∈ Q.drop z, M.particles read ψ h z b
          ≤ cDrop r c₀ b_cn Cap * Corridor.discard g α γ h r c₀ ψ T_full + Cap * (h ^ d * W) :=
            hdrop_part0
        _ ≤ cDrop r c₀ b_cn Cap * Corridor.discard g α γ h r c₀ ψ T_full +
              Cap * (((m : ℝ) ^ d / bDeep d r c₀ b_cn t_q) * Corridor.discard g α γ h r c₀ ψ T_full) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hW_disc0 hCap_pos.le)
        _ = C_drop_tot * Corridor.discard g α γ h r c₀ ψ T_full := by unfold C_drop_tot; ring
        _ ≤ C_drop_tot * (ξ * (n : ℝ)) := mul_le_mul_of_nonneg_left hdisc0 hC_drop_tot.le
        _ = (C_drop_tot * ξ) * (n : ℝ) := by ring
        _ ≤ (1 / 2 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hξ_drop (Nat.cast_nonneg n)
        _ = (n : ℝ) / 2 := by ring
    linarith
  -- Mass lower bound from retained
  have hmass_ge : (n : ℝ) ≤ 2 * Cap * h ^ d * mass (M.output read hp) Q.keep := by
    have hpart_le : ∑ z : Fin count, ∑ b ∈ Q.keep z, M.particles read ψ h z b ≤
        Cap * h ^ d * mass (M.output read hp) Q.keep := by
      have hmass_eq : mass (M.output read hp) Q.keep =
          jointMean M ψ (fun lbl _ => ((Q.keep (read lbl)).card : ℝ)) := by
        unfold mass Law.mean Field.output
        dsimp only
        have h1 : ∑ z : Fin count, M.raw read ψ z (fun _ => 1) * ((Q.keep z).card : ℝ) =
            ∑ z : Fin count, M.raw read ψ z (fun _ => ((Q.keep z).card : ℝ)) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          unfold Field.raw meanPotential
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [← integral_mul_const]
          refine integral_congr_ae (.of_forall fun x => by ring)
        rw [h1, sum_raw_eq_jointMean M read ψ (fun z => BM.const _)]
      rw [hpart_sum Q.keep, hmass_eq]
      have h2 : jointMean M ψ (fun lbl x => ∑ b ∈ Q.keep (read lbl), number h b x / h ^ d) ≤
          jointMean M ψ (fun lbl _ => Cap * ((Q.keep (read lbl)).card : ℝ)) := by
        refine jointMean_mono_ae M hp
          (fun lbl => BM.sum _ fun b _ => (number_bm h b).mul (BM.const (h ^ d)⁻¹))
          (fun lbl => BM.const _) ?_
        intro x hx_sep _ lbl _
        calc ∑ b ∈ Q.keep (read lbl), number h b x / h ^ d
            ≤ ∑ _b ∈ Q.keep (read lbl), Cap := Finset.sum_le_sum fun b _ => hu_cap hx_sep b
          _ = Cap * ((Q.keep (read lbl)).card : ℝ) := by
              simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have h3 : h ^ d * jointMean M ψ (fun lbl x => ∑ b ∈ Q.keep (read lbl), number h b x / h ^ d) ≤
          h ^ d * jointMean M ψ (fun lbl _ => Cap * ((Q.keep (read lbl)).card : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 hhd_pos.le
      rw [jointMean_const_mul] at h3
      linarith [show Cap * h ^ d * jointMean M ψ (fun lbl _ => ((Q.keep (read lbl)).card : ℝ)) =
        h ^ d * (Cap * jointMean M ψ (fun lbl _ => ((Q.keep (read lbl)).card : ℝ))) by ring]
    linarith
  -- Area0 bound
  have harea0_le : M.areaAt hp R 0 ≤ (2 / r) * ((n : ℝ) / h ^ d) := by
    rw [areaAt_eq_jointMean]
    have hconst : (2 / r) * ((n : ℝ) / h ^ d) =
        jointMean M ψ (fun _ _ => (2 / r) * ((n : ℝ) / h ^ d)) := by
      rw [jointMean_of_indep]
      unfold meanPotential
      have h1 : ∑ σ, ∫ x, (2 / r) * ((n : ℝ) / h ^ d) * ‖ψ.val σ x‖ ^ 2 =
          ((2 / r) * ((n : ℝ) / h ^ d)) * ∑ σ, ∫ x, ‖ψ.val σ x‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ => integral_const_mul _ _
      rw [h1, show (∑ σ, ∫ x, ‖ψ.val σ x‖ ^ 2) = 1 from hp.1, mul_one]
    rw [hconst]
    refine jointMean_mono_ae M hp
      (fun lbl => bm_of_positive M (H := fun S _ => Walls.count (wall M.loc R lbl) (M.occupied S) R 0)
        fun _ => BM.const _)
      (fun _ => BM.const _) ?_
    intro x hx_sep hx_in lbl hprob
    have hprops := sensor_label_props hB hd2 hh5 hr B₀ J hacc hx_sep
      (fun k => hcube_sub_B₀ (hx_in k)) hprob
    exact hprops.2.2.2.2.2
  -- Condition 6: variance
  have hvariance : (∑ z : Fin count, ∑ b ∈ Q.keep z, M.deviation read ψ h (r * h ^ d) z b) ≤
      (η * h ^ d) ^ 2 * mass (M.output read hp) Q.keep := by
    have hdev_eq : ∑ z : Fin count, ∑ b ∈ Q.keep z, M.deviation read ψ h (r * h ^ d) z b =
        (h ^ d) ^ 2 * jointMean M ψ (fun lbl x =>
          ∑ b ∈ Q.keep (read lbl), (number h b x / h ^ d - r) ^ 2) := by
      have h1 : ∑ z : Fin count, ∑ b ∈ Q.keep z, M.deviation read ψ h (r * h ^ d) z b =
          ∑ z : Fin count, M.raw read ψ z (fun x =>
            ∑ b ∈ Q.keep z, (number h b x - r * h ^ d) ^ 2) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        unfold Field.deviation Field.raw meanPotential
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hi b : Integrable (fun x =>
            Measurement.partitionProb label read (M.value x) z *
              (number h b x - r * h ^ d) ^ 2 * ‖ψ.val σ x‖ ^ 2) :=
          Tensor.integrable_bm ψ ((M.prob_bound read z).mul (bm_deviation h (r * h ^ d) b)) σ
        rw [← integral_finsetSum _ fun b _ => hi b]
        refine integral_congr_ae (.of_forall fun x => ?_)
        dsimp only
        rw [← Finset.sum_mul, Finset.mul_sum]
      rw [h1, sum_raw_eq_jointMean M read ψ (fun z => BM.sum _ fun b _ => bm_deviation h (r * h ^ d) b),
        ← jointMean_const_mul]
      congr 1
      funext lbl x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by field_simp [hhd_pos.ne']
    have hbm_hid (lbl : Fin P.sensors → Fin 2) :
        BM (fun x => ((hiddenCells (wall M.loc R lbl) (M.occupied (M.positive x)) R j).card : ℝ)) :=
      bm_of_positive M
        (H := fun S _ => ((hiddenCells (wall M.loc R lbl) (M.occupied S) R j).card : ℝ))
        fun _ => BM.const _
    have hmean_var : jointMean M ψ (fun lbl x =>
        ∑ b ∈ Q.keep (read lbl), (number h b x / h ^ d - r) ^ 2) ≤
        (Cap + r) ^ 2 * M.hiddenAt hp R j +
        C_var0 * meanPotential ψ (fun x =>
          ∑ y ∈ T_full, zPay g α γ h r c₀ T_full (fun b => number h b x / h ^ d) y) := by
      rw [hiddenAt_eq_jointMean, ← jointMean_of_indep M ψ, ← jointMean_const_mul,
        ← jointMean_const_mul, ← jointMean_add M ψ
          (fun lbl => (BM.const _).mul (hbm_hid lbl))
          (fun _ => (BM.const _).mul (BM.sum _ fun y _ => bm_zPay g α γ h r c₀ T_full y))]
      refine jointMean_mono_ae M hp
        (fun lbl => BM.sum _ fun b _ => by
          have := ((number_bm (n := n) h b).mul (BM.const (h ^ d)⁻¹)).sub (BM.const r)
          simpa only [div_eq_mul_inv, sq] using this.mul this)
        (fun lbl => ((BM.const _).mul (hbm_hid lbl)).add
          ((BM.const _).mul (BM.sum _ fun y _ => bm_zPay g α γ h r c₀ T_full y))) ?_
      intro x hx_sep hx_in lbl hprob
      have hprops := sensor_label_props hB hd2 hh5 hr B₀ J hacc hx_sep
        (fun k => hcube_sub_B₀ (hx_in k)) hprob
      exact pointwise_keep_variance hd0 hα hg hh0 hr hc₀ hb_cn_pos hCap_pos.le hJD0 hm1 hi
        (fun y => div_nonneg (Nat.cast_nonneg _) hhd_pos.le) (hu_cap hx_sep)
        (fun s hnz => (hprops.2.2.1 s hnz).1) (fun s hnz => (hprops.2.2.1 s hnz).2)
        (hIns_iff lbl) (hband_sub_T _ (hS_sub (read lbl))) (hpatch γ h hg hh0 hγh)
    have hdisc_div : meanPotential ψ (fun x =>
        ∑ y ∈ T_full, zPay g α γ h r c₀ T_full (fun b => number h b x / h ^ d) y) ≤
        ξ * ((n : ℝ) / h ^ d) := by
      have h1 := hdisc0
      rw [discard_eq_meanPotential g hh0 ψ T_full] at h1
      rw [mul_div_assoc', le_div_iff₀ hhd_pos]
      linarith
    have hhid_bound : M.hiddenAt hp R j ≤ θ * (2 / r) * ((n : ℝ) / h ^ d) := by
      have h1 := hhid_le.trans (mul_le_mul_of_nonneg_left harea0_le hθ_pos.le)
      linarith
    have hn_div : (n : ℝ) / h ^ d ≤ 2 * Cap * mass (M.output read hp) Q.keep := by
      rw [div_le_iff₀ hhd_pos]
      linarith [show 2 * Cap * mass (M.output read hp) Q.keep * h ^ d =
        2 * Cap * h ^ d * mass (M.output read hp) Q.keep by ring]
    have hsum_coeff : (Cap + r) ^ 2 * θ * (2 / r) * (2 * Cap) + C_var0 * ξ * (2 * Cap) ≤ η ^ 2 := by
      linarith [hθ_var, hξ_var, show C_var0 * ξ * (2 * Cap) = C_var0 * (2 * Cap) * ξ by ring]
    have hmass_nn : 0 ≤ mass (M.output read hp) Q.keep := by
      unfold mass
      exact (M.output read hp).nonnegative fun z => Nat.cast_nonneg _
    rw [hdev_eq, mul_pow]
    calc (h ^ d) ^ 2 * jointMean M ψ (fun lbl x =>
            ∑ b ∈ Q.keep (read lbl), (number h b x / h ^ d - r) ^ 2)
        ≤ (h ^ d) ^ 2 * ((Cap + r) ^ 2 * M.hiddenAt hp R j +
            C_var0 * meanPotential ψ (fun x =>
              ∑ y ∈ T_full, zPay g α γ h r c₀ T_full (fun b => number h b x / h ^ d) y)) :=
          mul_le_mul_of_nonneg_left hmean_var (sq_nonneg _)
      _ ≤ (h ^ d) ^ 2 * ((Cap + r) ^ 2 * (θ * (2 / r) * ((n : ℝ) / h ^ d)) +
            C_var0 * (ξ * ((n : ℝ) / h ^ d))) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hhid_bound (sq_nonneg _))
            (mul_le_mul_of_nonneg_left hdisc_div hC_var0.le)) (sq_nonneg _)
      _ = (h ^ d) ^ 2 * (((Cap + r) ^ 2 * θ * (2 / r) + C_var0 * ξ) * ((n : ℝ) / h ^ d)) := by ring
      _ ≤ (h ^ d) ^ 2 * (((Cap + r) ^ 2 * θ * (2 / r) + C_var0 * ξ) *
            (2 * Cap * mass (M.output read hp) Q.keep)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn_div (by positivity)) (sq_nonneg _)
      _ = (h ^ d) ^ 2 * (((Cap + r) ^ 2 * θ * (2 / r) * (2 * Cap) + C_var0 * ξ * (2 * Cap)) *
            mass (M.output read hp) Q.keep) := by ring
      _ ≤ (h ^ d) ^ 2 * (η ^ 2 * mass (M.output read hp) Q.keep) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_coeff hmass_nn) (sq_nonneg _)
      _ = η ^ 2 * (h ^ d) ^ 2 * mass (M.output read hp) Q.keep := by ring
  -- Condition 7: exposed (WallBound)
  have hexp_sub_act {x : Position d n} (hx_sep : separated x)
      (hx_in : ∀ k, x k ∈ QuantumVDW.cube d L) {lbl : Fin P.sensors → Fin 2}
      (hprob : 0 < Measurement.familyProb label (M.value x) lbl) :
      expLayer (D0 δ) m i (S_of (read lbl)) ⊆
        active (wall M.loc R lbl) (M.occupied (M.positive x)) R (scale R ^ j) := by
    have hprops := sensor_label_props hB hd2 hh5 hr B₀ J hacc hx_sep
      (fun k => hcube_sub_B₀ (hx_in k)) hprob
    intro b hb
    have hb_band : b ∈ band (D0 δ) (3 * m + 2) (S_of (read lbl)) :=
      band_mono (D0 δ) (by omega) _ (Finset.mem_sdiff.mp hb).1
    have hb_notIns : b ∉ S_of (read lbl) := fun hI =>
      (Finset.mem_sdiff.mp hb).2 (by
        rw [← band_zero (D0 δ) (S_of (read lbl))] at hI
        exact band_mono (D0 δ) (by omega) _ hI)
    obtain ⟨hb_vis, hb_nz⟩ := band_not_zero (hIns_iff lbl) hb_band hb_notIns
    exact Finset.mem_filter.mpr ⟨(hprops.2.2.1 b hb_nz).1, ⟨b, hb_vis, Near.refl _ b⟩⟩
  have hexposed : WallBound g α γ h (M.output read hp) Q.keep W := by
    have houtput_mean (f : Fin count → ℝ) :
        (M.output read hp).mean f = jointMean M ψ (fun lbl _ => f (read lbl)) := by
      unfold Law.mean Field.output
      dsimp only
      have h1 : ∑ z : Fin count, M.raw read ψ z (fun _ => 1) * f z =
          ∑ z : Fin count, M.raw read ψ z (fun _ => f z) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        unfold Field.raw meanPotential
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← integral_mul_const]
        refine integral_congr_ae (.of_forall fun x => by ring)
      rw [h1, sum_raw_eq_jointMean M read ψ (fun z => BM.const _)]
    refine ⟨?_, ?_⟩
    · unfold edgeCount
      rw [houtput_mean, hW_eq]
      refine jointMean_mono_ae M hp (fun _ => BM.const _) hbm_W ?_
      intro x hx_sep hx_in lbl hprob
      exact_mod_cast Finset.card_le_card
        ((boundaryCells_sub_expLayer (D0_ge_one δ) hi).trans (hexp_sub_act hx_sep hx_in hprob))
    · intro k hk
      have hkD0 : Near (D0 δ) 0 k := highFactor_pos_near g hα hg hh0 hγh hk
      unfold holes miss sumSeed
      rw [houtput_mean, hW_eq]
      refine jointMean_mono_ae M hp (fun _ => BM.const _) hbm_W ?_
      intro x hx_sep hx_in lbl hprob
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_le_card fun b hb => by
        obtain ⟨hbK, hbout⟩ := Finset.mem_filter.mp hb
        exact hexp_sub_act hx_sep hx_in hprob (exposed_mem_expLayer hi hbK hkD0 hbout)
  -- Condition 8: price
  have hprice : 2 * (A_cut / 2) * h ^ d * W ≤
      ∑ z : Fin count, M.credit read ψ α γ h r c ε z (Q.keep z) (Q.drop z) := by
    have hdrop_part : ∑ z : Fin count, ∑ b ∈ Q.drop z, M.particles read ψ h z b ≤
        cDrop r c b_cn Cap * (2 * h ^ d * gainFn i) + Cap * (h ^ d * W) := by
      rw [hpart_sum Q.drop, hgain_eq i, hW_eq]
      have hmean : jointMean M ψ (fun lbl x => ∑ b ∈ Q.drop (read lbl), number h b x / h ^ d) ≤
          cDrop r c b_cn Cap * (2 * jointMean M ψ (fun lbl x =>
            (1 / 2 : ℝ) * ∑ b ∈ Q.drop (read lbl),
              zPay g α γ h r c (Q.drop (read lbl)) (fun y => number h y x / h ^ d) b)) +
          Cap * jointMean M ψ (fun lbl x =>
            ((active (wall M.loc R lbl) (M.occupied (M.positive x)) R (scale R ^ j)).card : ℝ)) := by
        rw [← jointMean_const_mul, ← jointMean_const_mul, ← jointMean_const_mul,
          ← jointMean_add M ψ
            (fun lbl => (BM.const _).mul ((BM.const _).mul ((BM.const _).mul
              (BM.sum _ fun b _ => bm_zPay g α γ h r c _ b))))
            (fun lbl => (BM.const _).mul (hbm_W lbl))]
        refine jointMean_mono_ae M hp
          (fun lbl => BM.sum _ fun b _ => (number_bm h b).mul (BM.const (h ^ d)⁻¹))
          (fun lbl => ((BM.const _).mul ((BM.const _).mul ((BM.const _).mul
            (BM.sum _ fun b _ => bm_zPay g α γ h r c _ b)))).add
            ((BM.const _).mul (hbm_W lbl))) ?_
        intro x hx_sep hx_in lbl hprob
        have hprops := sensor_label_props hB hd2 hh5 hr B₀ J hacc hx_sep
          (fun k => hcube_sub_B₀ (hx_in k)) hprob
        have hp_drop := pointwise_drop_particles hα hg hh0 hr hc hb_cn_pos hCap_pos hJD0 hi
          (fun y => div_nonneg (Nat.cast_nonneg _) hhd_pos.le) (hu_cap hx_sep)
          (fun y hy => by
            change number h y x / h ^ d = 0
            rw [number_zero_of_not_mem hh0 (fun k => hcube_sub_B₀ (hx_in k)) hy, zero_div])
          (fun s hnz => (hprops.2.2.1 s hnz).1) hprops.2.2.2.2.1 (hIns_iff lbl)
          Finset.Subset.rfl hB₀_hull (hpatch γ h hg hh0 hγh)
        have halg : cDrop r c b_cn Cap * (2 * ((1 / 2 : ℝ) * ∑ b ∈ Q.drop (read lbl),
              zPay g α γ h r c (Q.drop (read lbl)) (fun y => number h y x / h ^ d) b)) =
            cDrop r c b_cn Cap * ∑ b ∈ Q.drop (read lbl),
              zPay g α γ h r c (Q.drop (read lbl)) (fun y => number h y x / h ^ d) b := by ring
        rw [halg]
        exact hp_drop
      have hmul := mul_le_mul_of_nonneg_left hmean hhd_pos.le
      linarith
    have h3eps : 3 * ε * ∑ z : Fin count, ∑ b ∈ Q.drop z, M.particles read ψ h z b ≤
        h ^ d * gainFn i + A_cut * h ^ d * W := by
      have hgain_nn : 0 ≤ gainFn i := by
        rw [hgain_eq i]
        have h0 : (0 : ℝ) = jointMean M ψ (fun _ _ => 0) := by simp [jointMean, meanPotential]
        rw [h0]
        refine jointMean_mono_ae M hp (fun _ => BM.const 0)
          (fun lbl => (BM.const _).mul (BM.sum _ fun b _ => bm_zPay g α γ h r c _ b)) ?_
        intro x _ _ lbl _
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun b _ =>
          zPay_nonneg hα hg hh0 hc.le (fun y => div_nonneg (Nat.cast_nonneg _) hhd_pos.le) b)
      calc 3 * ε * ∑ z : Fin count, ∑ b ∈ Q.drop z, M.particles read ψ h z b
          ≤ 3 * ε * (cDrop r c b_cn Cap * (2 * h ^ d * gainFn i) + Cap * (h ^ d * W)) :=
            mul_le_mul_of_nonneg_left hdrop_part (by positivity)
        _ = (3 * ε * cDrop r c b_cn Cap) * (2 * h ^ d * gainFn i) +
              (3 * ε * Cap) * (h ^ d * W) := by ring
        _ ≤ (1 / 2 : ℝ) * (2 * h ^ d * gainFn i) + A_cut * (h ^ d * W) :=
            add_le_add (mul_le_mul_of_nonneg_right hε_drop (by positivity))
              (mul_le_mul_of_nonneg_right hε_A (by positivity))
        _ = h ^ d * gainFn i + A_cut * h ^ d * W := by ring
    have hcred_eq : ∑ z : Fin count, M.credit read ψ α γ h r c ε z (Q.keep z) (Q.drop z) =
        2 * h ^ d * gainFn i -
        3 * ε * (∑ z : Fin count, ∑ b ∈ Q.drop z, M.particles read ψ h z b) -
        h ^ d * lossFn i := by
      unfold Field.credit
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      unfold gainFn lossFn
      dsimp only [Q]
      have h1 : 2 * h ^ d * (1 / (2 * h ^ d)) = 1 := by field_simp [hhd_pos.ne']
      have h2 : h ^ d * (1 / h ^ d) = 1 := by field_simp [hhd_pos.ne']
      rw [← mul_assoc (2 * h ^ d), h1, one_mul, ← mul_assoc (h ^ d), h2, one_mul]
    rw [hcred_eq]
    have hmul_cut := mul_le_mul_of_nonneg_left hcut hhd_pos.le
    linarith
  exact ⟨Q, hreads, fun z => by rw [hunion_T z]; exact hcube_sub_T, hdisj_KD, le_rfl,
    hretained, hvariance, hexposed, hprice⟩

theorem ground_results (g : Gas d) (hrel : Published.Rellich) :
    SelfBinding g ∧ Drop g :=
  ground_of_occupation g hrel fun _ _ _ data => occupation_problem data

end QuantumVDW.Walls

namespace QuantumVDW
variable {d : ℕ}

/-- All four main results from published inputs and the single remaining
positive-temperature two-phase comparison. Theorems 1.3 (`SelfBinding`) and
1.4 (`Drop`) are unconditionally proved here (using only `Published.Rellich`
for ground-state attainment in 1.4). -/
theorem main_targets (g : Gas d)
    (thermal : Published.ThermalLimit g) (ref : Published.ThermalReference g)
    (ssa : Published.FockEntropy g) (rellich : Published.Rellich)
    (phases : PhaseComparisons g) :
    DensityJump g ∧ (TypicalStrengths g.reference (closePacking d) ∧ UniformRange g.reference g.p) ∧
    SelfBinding g ∧ Drop g :=
  occupation_targets g thermal ref ssa rellich phases
    (fun _ _ _ data => Walls.occupation_problem data)

end QuantumVDW
