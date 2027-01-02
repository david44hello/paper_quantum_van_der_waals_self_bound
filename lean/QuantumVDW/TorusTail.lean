module

public import QuantumVDW.TorusPay

/-!
# Case A tail bounds: false labels (Lemma 3.7) and partition entropy (Lemma 3.11)
## version 0.10 — 20261226. Uses `tor_animal_count`, `Measurement.false_label_prob_le`, `entropy_fiber_bound`, and `entropy_prod_le`.
-/

@[expose] public section
open Set Filter Topology
noncomputable section

namespace QuantumVDW.TwoPhase
open Torus Measurement Glue

variable {d ν : ℕ}

/-! ## Connected components of `torVisWall` have cardinality `> N` -/

/-- Connected component of `b` inside `Γ : Finset (Block d ν)`. -/
def torCompOf [NeZero ν] (Γ : Finset (Block d ν)) (b : Block d ν) : Finset (Block d ν) := by
  classical
  exact Γ.filter fun c => Relation.ReflTransGen (fun x y => TorNb x y ∧ y ∈ Γ) b c

lemma mem_torCompOf_self [NeZero ν] {Γ : Finset (Block d ν)} {b : Block d ν} (hb : b ∈ Γ) :
    b ∈ torCompOf Γ b := by
  classical
  exact Finset.mem_filter.mpr ⟨hb, .refl⟩

lemma torCompOf_sub [NeZero ν] (Γ : Finset (Block d ν)) (b : Block d ν) :
    torCompOf Γ b ⊆ Γ := by
  classical
  exact Finset.filter_subset _ _

lemma torCompOf_symm [NeZero ν] {Γ : Finset (Block d ν)} {b c : Block d ν}
    (hb : b ∈ Γ) (hc : c ∈ torCompOf Γ b) : b ∈ torCompOf Γ c := by
  classical
  have hpath := (Finset.mem_filter.mp hc).2
  refine Finset.mem_filter.mpr ⟨hb, ?_⟩
  clear hc
  induction hpath with
  | refl => exact .refl
  | @tail u v hprev hstep ih =>
    have hmid : u ∈ Γ := by
      cases hprev with
      | refl => exact hb
      | tail _ hs => exact hs.2
    exact Relation.ReflTransGen.head ⟨hstep.1.symm, hmid⟩ ih

lemma torCompOf_eq [NeZero ν] {Γ : Finset (Block d ν)} {b c : Block d ν}
    (hb : b ∈ Γ) (hc : c ∈ torCompOf Γ b) : torCompOf Γ c = torCompOf Γ b := by
  classical
  have hpath := (Finset.mem_filter.mp hc).2
  have hrev := (Finset.mem_filter.mp (torCompOf_symm hb hc)).2
  ext x
  simp only [torCompOf, Finset.mem_filter]
  exact ⟨fun ⟨hx, hcx⟩ => ⟨hx, hpath.trans hcx⟩, fun ⟨hx, hbx⟩ => ⟨hx, hrev.trans hbx⟩⟩

lemma torCompOf_conn [NeZero ν] {Γ : Finset (Block d ν)} {b : Block d ν} (hb : b ∈ Γ) :
    TorConn (torCompOf Γ b) := by
  classical
  refine ⟨⟨b, mem_torCompOf_self hb⟩, fun x hx y hy => ?_⟩
  have hxΓ : x ∈ Γ := torCompOf_sub Γ b hx
  have hpath : Relation.ReflTransGen (fun u v => TorNb u v ∧ v ∈ Γ) x y :=
    ((Finset.mem_filter.mp (torCompOf_symm hb hx)).2).trans (Finset.mem_filter.mp hy).2
  -- Every intermediate vertex along hpath from x ∈ torCompOf Γ b lies in torCompOf Γ b!
  have hbase : Relation.ReflTransGen (fun u v => TorNb u v ∧ v ∈ Γ) b x :=
    (Finset.mem_filter.mp hx).2
  clear hy
  induction hpath with
  | refl => exact .refl
  | tail hprev hstep ih =>
    exact ih.tail ⟨hstep.1, Finset.mem_filter.mpr ⟨hstep.2, (hbase.trans hprev).tail hstep⟩⟩

/-- Set of connected components of `Γ : Finset (Block d ν)`. -/
def torComps [NeZero ν] (Γ : Finset (Block d ν)) : Finset (Finset (Block d ν)) := by
  classical
  exact Γ.image (torCompOf Γ)

lemma torComps_disjoint [NeZero ν] (Γ : Finset (Block d ν)) :
    (torComps Γ : Set (Finset (Block d ν))).PairwiseDisjoint id := by
  classical
  intro w₁ hw1 w₂ hw2 hne
  obtain ⟨b₁, hb1, rfl⟩ := Finset.mem_image.mp hw1
  obtain ⟨b₂, hb2, rfl⟩ := Finset.mem_image.mp hw2
  refine Finset.disjoint_left.mpr fun x hx1 hx2 => hne ?_
  rw [← torCompOf_eq hb1 hx1, torCompOf_eq hb2 hx2]

lemma torComps_biUnion [NeZero ν] (Γ : Finset (Block d ν)) :
    (torComps Γ).biUnion id = Γ := by
  classical
  ext b
  simp only [Finset.mem_biUnion, id_eq, torComps, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨c, _, rfl⟩, hbc⟩; exact torCompOf_sub Γ c hbc
  · intro hb; exact ⟨torCompOf Γ b, ⟨b, hb, rfl⟩, mem_torCompOf_self hb⟩

lemma torComps_sum_card [NeZero ν] (Γ : Finset (Block d ν)) :
    ∑ w ∈ torComps Γ, w.card = Γ.card := by
  change ∑ w ∈ torComps Γ, (id w).card = Γ.card
  rw [← Finset.card_biUnion (torComps_disjoint Γ), torComps_biUnion]

/-- Every connected component `w` of `torVisWall lbl R N` has cardinality `> N`
whenever `2 * N + 2 < ν`. -/
lemma torVisWall_comp_card_gt [NeZero ν] (hd : 2 ≤ d) (lbl : Block d ν → Fin 3)
    {R N : ℕ} (hR : 1 ≤ R) (hNν : 2 * N + 2 < ν)
    {w : Finset (Block d ν)} (hw : w ∈ torComps (torVisWall lbl R N)) :
    N < w.card := by
  classical
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hw
  set Z : Set (Site d) := {s | siteType lbl R s = 0}
  have hcG := (mem_torVisWall_iff lbl R N (torLift c)).mp (by rwa [torProj_torLift])
  set W : Set (Site d) := {s | Conn Z (torLift c) s}
  have hW_comp : IsComp Z W := ⟨torLift c, hcG.1, rfl⟩
  have hdt1 := (domainTypes d hd (siteType lbl R) (SmallShape d N)
    (fun _ _ hnb h1 h2 => siteType_nb lbl hR hnb h1 h2) (smallShape_fin Z N)).1
  have hW_vis : ∀ s ∈ W, torProj ν s ∈ torVisWall lbl R N := fun s hs =>
    (mem_torVisWall_iff lbl R N s).mpr ⟨hs.right, fun hsH =>
      hcG.2 (hdt1 W hW_comp ⟨s, hs, hsH⟩ (Conn.refl hcG.1))⟩
  -- Every s ∈ W projects into torCompOf (torVisWall lbl R N) c!
  have hW_in_comp : ∀ s ∈ W, torProj ν s ∈ torCompOf (torVisWall lbl R N) c := by
    intro s hs
    have hconn : Conn Z (torLift c) s := hs
    refine hconn.ind (P := fun u => torProj ν u ∈ torCompOf (torVisWall lbl R N) c)
      (by rw [torProj_torLift]; exact mem_torCompOf_self hc) fun u v hu huv hvZ ih => ?_
    have hv_inW : v ∈ W := hu.step huv hvZ
    have hv_vis : torProj ν v ∈ torVisWall lbl R N := hW_vis v hv_inW
    by_cases heq : torProj ν u = torProj ν v
    · rwa [← heq]
    · have hnb : TorNb (torProj ν u) (torProj ν v) :=
        ⟨heq, (torDist_proj_le u v).trans (Finset.sup_le fun i _ => by have := abs_le.mp (huv.2 i); omega)⟩
      exact Finset.mem_filter.mpr ⟨hv_vis, (Finset.mem_filter.mp ih).2.tail ⟨hnb, hv_vis⟩⟩
  -- W ∉ SmallShape d N, so W cannot be contained in the ball of radius N around torLift c?
  -- Wait: W can have diameter > N, so either W is infinite or W.ncard > N!
  -- Build a finite connected subset V ⊆ W with torLift c ∈ V and V.card = N + 1 (by greedy neighbor step)!
  have hW_big : ∀ V : Finset (Site d), (∀ s ∈ V, s ∈ W) → torLift c ∈ V → V.card ≤ N →
      ∃ y : Site d, y ∈ W ∧ y ∉ V := by
    intro V hVW hcV hcard
    by_contra! hall
    -- Then W ⊆ V (finite!) and every pair in W has distance ≤ V.card - 1 ≤ N!
    have hW_sub : W ⊆ (V : Set (Site d)) := fun s hs => hall s hs
    have hW_fin : W.Finite := V.finite_toSet.subset hW_sub
    have hW_card : W.ncard ≤ N := by
      calc W.ncard ≤ (V : Set (Site d)).ncard := Set.ncard_le_ncard hW_sub V.finite_toSet
        _ = V.card := Set.ncard_coe_finset V
        _ ≤ N := hcard
    -- By exists_cube (GridProof.lean), every pair x, y ∈ W has |x i - y i| ≤ W.ncard - 1 ≤ N!
    obtain ⟨m, M, hbox, hside⟩ := exists_cube hW_comp.isConn hW_fin
    have hsmall : W ∈ SmallShape d N := ⟨hW_fin, fun x hx y hy i => by
      have h1 := Set.mem_Icc.mp (hbox hx)
      have h2 := Set.mem_Icc.mp (hbox hy)
      have h3 : M i + 1 - m i ≤ (W.ncard : ℤ) := hside i
      have hx1 : m i ≤ x i := h1.1 i
      have hx2 : x i ≤ M i := h1.2 i
      have hy1 : m i ≤ y i := h2.1 i
      have hy2 : y i ≤ M i := h2.2 i
      have hWcZ : (W.ncard : ℤ) ≤ (N : ℤ) := by exact_mod_cast hW_card
      omega⟩
    exact hcG.2 ⟨W, hW_comp, hW_fin, hsmall, sub_hull W (Conn.refl hcG.1)⟩
  -- Build V : Finset (Site d) of size N + 1 containing torLift c with ∀ x ∈ V, ∀ i, |x i - torLift c i| ≤ N!
  have hbuild : ∀ k ≤ N + 1, ∃ V : Finset (Site d),
      V.card = k ∧ (∀ s ∈ V, s ∈ W) ∧ (k ≥ 1 → torLift c ∈ V) ∧
      ∀ s ∈ V, ∀ i, (s i - torLift c i).natAbs ≤ k - 1 := by
    intro k
    induction k with
    | zero => intro _; exact ⟨∅, rfl, by simp, by omega, by simp⟩
    | succ k ih =>
      intro hk
      by_cases hk0 : k = 0
      · subst hk0
        exact ⟨{torLift c}, Finset.card_singleton _, fun s hs => by
          rw [Finset.mem_singleton.mp hs]; exact Conn.refl hcG.1,
          fun _ => Finset.mem_singleton_self _, fun s hs i => by
          rw [Finset.mem_singleton.mp hs]; simp⟩
      · obtain ⟨V, hVc, hVW, hcV, hVrad⟩ := ih (by omega)
        have hcV' : torLift c ∈ V := hcV (by omega)
        obtain ⟨y0, hy0W, hy0V⟩ := hW_big V hVW hcV' (by omega)
        -- Find an edge (x, y) with x ∈ V, y ∈ W \ V, Nb x y!
        have hex_edge : ∃ x ∈ V, ∃ y, y ∈ W ∧ y ∉ V ∧ Nb x y := by
          have hnot_sub : ¬ W ⊆ (V : Set (Site d)) := fun h => hy0V (h hy0W)
          obtain ⟨x, hxV, y, hyW, hyV, hxy⟩ := exists_nb_of_ssubset hW_comp.isConn (Conn.refl hcG.1) hcV' hnot_sub
          exact ⟨x, hxV, y, hyW, hyV, hxy⟩
        obtain ⟨x, hxV, y, hyW, hyV, hxy⟩ := hex_edge
        refine ⟨insert y V, by rw [Finset.card_insert_of_notMem hyV, hVc], fun s hs => ?_,
          fun _ => Finset.mem_insert_of_mem hcV', fun s hs i => ?_⟩
        · rcases Finset.mem_insert.mp hs with rfl | hsV
          · exact hyW
          · exact hVW s hsV
        · rcases Finset.mem_insert.mp hs with rfl | hsV
          · have h1 := hVrad x hxV i
            have h2 := abs_le.mp (hxy.2 i)
            omega
          · exact (hVrad s hsV i).trans (by omega)
  obtain ⟨V, hVc, hVW, _, hVrad⟩ := hbuild (N + 1) le_rfl
  -- torProj ν is injective on V since ∀ s ∈ V, |s i - torLift c i| ≤ N and 2*N + 2 < ν!
  have hinj : Set.InjOn (torProj ν) (V : Set (Site d)) := by
    intro s₁ hs1 s₂ hs2 heq
    funext i
    have hdiv : ((ν : ℤ) ∣ s₁ i - s₂ i) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hi := congrFun heq i; simp only [torProj] at hi; simp [hi]
    have h1 := hVrad s₁ hs1 i; have h2 := hVrad s₂ hs2 i
    rcases hdiv with ⟨q, hq⟩
    have hq0 : q = 0 := by
      have h1z : -(N : ℤ) ≤ s₁ i - torLift c i ∧ s₁ i - torLift c i ≤ (N : ℤ) := by omega
      have h2z : -(N : ℤ) ≤ s₂ i - torLift c i ∧ s₂ i - torLift c i ≤ (N : ℤ) := by omega
      have hνz : 2 * (N : ℤ) + 2 < (ν : ℤ) := by exact_mod_cast hNν
      by_contra hne0
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · have : (ν : ℤ) * q ≤ -(ν : ℤ) := by nlinarith
        omega
      · have : (ν : ℤ) ≤ (ν : ℤ) * q := by nlinarith
        omega
    rw [hq0, mul_zero] at hq; omega
  have hsub : V.image (torProj ν) ⊆ torCompOf (torVisWall lbl R N) c := by
    intro b hb
    obtain ⟨s, hsV, rfl⟩ := Finset.mem_image.mp hb
    exact hW_in_comp s (hVW s hsV)
  have hle : V.card ≤ (torCompOf (torVisWall lbl R N) c).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  omega

/-! ## Lemma 3.7: False labels are rare near visible walls -/

open Classical in
/-- Product probability of an all-false event on a subset `S` is at most `exp (-B/2) ^ S.card`. -/
lemma familyProb_all_false_le [NeZero ν] {ψ : ℝ → ℝ} (hψ : IsCutoff ψ) {B ζ l r : ℝ}
    (hB : 0 ≤ B) (hζ : 0 < ζ) (hρ : 4 * ζ ≤ |l - r|) (m : Block d ν → ℝ)
    (S : Finset (Block d ν)) :
    ∑ lbl ∈ Finset.univ.filter (fun lbl : Block d ν → Fin 3 =>
        ∀ b ∈ S, IsFalseLabel ζ l r (m b) (lbl b)),
      familyProb (labelProb ψ B ζ l r) m lbl ≤
      Real.exp (-B / 2) ^ S.card := by
  classical
  -- Factor ∑_{lbl} ∏_b p(lbl b, m b) = ∏_b (∑_{g : b ∈ S → false} p(g, m b))!
  let allowed : Block d ν → Finset (Fin 3) := fun b =>
    if b ∈ S then Finset.univ.filter (fun g => IsFalseLabel ζ l r (m b) g) else Finset.univ
  have hfilt_eq : (Finset.univ.filter fun lbl : Block d ν → Fin 3 =>
      ∀ b ∈ S, IsFalseLabel ζ l r (m b) (lbl b)) = Fintype.piFinset allowed := by
    ext lbl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, allowed]
    constructor
    · intro h b
      by_cases hb : b ∈ S
      · simp [hb, h b hb]
      · simp [hb]
    · intro h b hb
      have h1 := h b
      simp only [hb, ite_true, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      exact h1
  unfold familyProb
  have hrew : ∑ lbl ∈ Finset.univ.filter (fun lbl : Block d ν → Fin 3 =>
        ∀ b ∈ S, IsFalseLabel ζ l r (m b) (lbl b)),
      ∏ b : Block d ν, labelProb ψ B ζ l r (lbl b) (m b) =
      ∑ lbl : Block d ν → Fin 3, ∏ b : Block d ν,
        if lbl b ∈ allowed b then labelProb ψ B ζ l r (lbl b) (m b) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun lbl _ => ?_
    by_cases hlbl : ∀ b ∈ S, IsFalseLabel ζ l r (m b) (lbl b)
    · rw [ite_eq_left hlbl]
      refine Finset.prod_congr rfl fun b _ => (ite_eq_left ?_).symm
      dsimp only [allowed]; split_ifs with hb
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlbl b hb⟩
      · exact Finset.mem_univ _
    · rw [ite_eq_right hlbl]
      push Not at hlbl; obtain ⟨b₀, hb₀, hnf⟩ := hlbl
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ b₀) (ite_eq_right ?_)
      dsimp only [allowed]; rw [ite_eq_left hb₀]; simp [hnf]
  rw [hrew, ← Fintype.prod_sum (fun (b : Block d ν) (g : Fin 3) =>
    if g ∈ allowed b then labelProb ψ B ζ l r g (m b) else 0)]
  have hprod_eq : ∏ b : Block d ν, ∑ g : Fin 3, (if g ∈ allowed b then labelProb ψ B ζ l r g (m b) else 0) =
      ∏ b ∈ S, ∑ g ∈ Finset.univ.filter (fun g => IsFalseLabel ζ l r (m b) g),
        labelProb ψ B ζ l r g (m b) := by
    have hfac (b : Block d ν) :
        ∑ g : Fin 3, (if g ∈ allowed b then labelProb ψ B ζ l r g (m b) else 0) =
        ∑ g ∈ allowed b, labelProb ψ B ζ l r g (m b) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [hfac]
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    · refine Finset.prod_congr rfl fun b hb => by simp [allowed, hb]
    · intro b _ hb; simp [allowed, hb, sum_labelProb]
  rw [hprod_eq]
  have hprod_le : ∀ T : Finset (Block d ν),
      ∏ b ∈ T, ∑ g ∈ Finset.univ.filter (fun g => IsFalseLabel ζ l r (m b) g),
        labelProb ψ B ζ l r g (m b) ≤ ∏ _b ∈ T, Real.exp (-B / 2) := fun T => by
    induction T using Finset.induction_on with
    | empty => simp
    | insert b s hb ih =>
      rw [Finset.prod_insert hb, Finset.prod_insert hb]
      exact mul_le_mul (false_label_prob_le hψ hζ l r hB hρ (m b)) ih
        (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (labelProb_pos _ _ _ _ _ _ _).le)
        (Real.exp_pos _).le
  exact (hprod_le S).trans (by simp)

open Classical in
/-- **Lemma 3.7 (pointwise in `m`)**: expected number of false labels within `R` of `Γ`
under the product label law is at most `(η/2) * E[|Γ|]` plus a tail exponential in `B`! -/
theorem tor_false_labels_pointwise [NeZero ν] (hd : 2 ≤ d) {ψ : ℝ → ℝ} (hψ : IsCutoff ψ)
    {B ζ l r η : ℝ} (hB : 0 ≤ B) (hζ : 0 < ζ) (hρ : 4 * ζ ≤ |l - r|) (hη : 0 < η)
    {R N : ℕ} (hR : 1 ≤ R) (hNν : 2 * N + 2 < ν) (m : Block d ν → ℝ) :
    let haloR (w : Finset (Block d ν)) := Finset.univ.filter fun b => ∃ c ∈ w, torDist b c ≤ R
    let fΓ (lbl : Block d ν → Fin 3) :=
      ((haloR (torVisWall lbl R N)).filter fun b => IsFalseLabel ζ l r (m b) (lbl b)).card
    ∑ lbl : Block d ν → Fin 3, familyProb (labelProb ψ B ζ l r) m lbl * (fΓ lbl : ℝ) ≤
      (η / 2) * (∑ lbl : Block d ν → Fin 3,
        familyProb (labelProb ψ B ζ l r) m lbl * ((torVisWall lbl R N).card : ℝ)) +
      (ν : ℝ) ^ d * ∑ k ∈ Finset.Icc (N + 1) (ν ^ d),
        ((9 : ℝ) ^ d) ^ k * (((2 * R + 1 : ℕ) : ℝ) ^ d * (k : ℝ)) *
          ((2 : ℝ) ^ ((2 * R + 1) ^ d)) ^ k * Real.exp (-(η * B / 4) * (k : ℝ)) := by
  classical
  intro haloR fΓ
  have hfp_nn (lbl : Block d ν → Fin 3) : 0 ≤ familyProb (labelProb ψ B ζ l r) m lbl :=
    Finset.prod_nonneg fun _ _ => (labelProb_pos _ _ _ _ _ _ _).le
  have hball_card (c0 : Block d ν) :
      (Finset.univ.filter fun b : Block d ν => torDist b c0 ≤ R).card ≤ (2 * R + 1) ^ d := by
    let f : Site d → Block d ν := fun s => c0 + torProj ν s
    have hsub : (Finset.univ.filter fun b : Block d ν => torDist b c0 ≤ R) ⊆
        (radiusSet d R).image f := by
      intro b hb
      obtain ⟨t, htproj, htdist⟩ := exists_lift_dist (torLift c0) b
      refine Finset.mem_image.mpr ⟨t - torLift c0, ?_, ?_⟩
      · rw [mem_radius]; intro a
        have h1 := htdist a; rw [torProj_torLift] at h1
        have h2 := torDist_le_iff.mp (Finset.mem_filter.mp hb).2 a
        have hsym : torCoord (b a - c0 a) = torCoord (c0 a - b a) := by rw [← neg_sub, torCoord_neg]
        simp only [Pi.sub_apply]; rw [abs_le]; omega
      · funext a; have := congrFun htproj a
        simp only [f, torProj, Pi.add_apply, Pi.sub_apply] at this ⊢
        rw [← this]; simp [torLift]
    calc _ ≤ ((radiusSet d R).image f).card := Finset.card_le_card hsub
      _ ≤ (radiusSet d R).card := Finset.card_image_le
      _ = (2 * R + 1) ^ d := by
          simp only [radiusSet, Pi.card_Icc, Int.card_Icc, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]; congr 1; omega
  have hhalo_card (w : Finset (Block d ν)) : (haloR w).card ≤ (2 * R + 1) ^ d * w.card := by
    have hsub : haloR w ⊆ w.biUnion fun c => Finset.univ.filter fun b => torDist b c ≤ R := by
      intro b hb
      obtain ⟨c, hc, hd1⟩ := (Finset.mem_filter.mp hb).2
      exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hd1⟩⟩
    calc (haloR w).card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ w, (2 * R + 1) ^ d := Finset.sum_le_sum fun c _ => hball_card c
      _ = (2 * R + 1) ^ d * w.card := by simp [mul_comm]
  -- For any lbl, fΓ lbl ≤ ∑ w ∈ torComps Γ, fw w lbl
  let fw (w : Finset (Block d ν)) (lbl : Block d ν → Fin 3) : ℕ :=
    ((haloR w).filter fun b => IsFalseLabel ζ l r (m b) (lbl b)).card
  have hfΓ_le (lbl : Block d ν → Fin 3) :
      (fΓ lbl : ℝ) ≤ (η / 2) * ((torVisWall lbl R N).card : ℝ) +
        ∑ w ∈ Finset.univ.filter (fun w : Finset (Block d ν) => TorConn w ∧ N < w.card),
          if (η / 2) * (w.card : ℝ) < (fw w lbl : ℝ) then (fw w lbl : ℝ) else 0 := by
    have hsub : ((haloR (torVisWall lbl R N)).filter fun b => IsFalseLabel ζ l r (m b) (lbl b)) ⊆
        (torComps (torVisWall lbl R N)).biUnion fun w =>
          (haloR w).filter fun b => IsFalseLabel ζ l r (m b) (lbl b) := by
      intro b hb
      obtain ⟨hbh, hbf⟩ := Finset.mem_filter.mp hb
      obtain ⟨c, hcΓ, hbc⟩ := (Finset.mem_filter.mp hbh).2
      refine Finset.mem_biUnion.mpr ⟨torCompOf (torVisWall lbl R N) c,
        Finset.mem_image.mpr ⟨c, hcΓ, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ b, c, mem_torCompOf_self hcΓ, hbc⟩, hbf⟩⟩
    have hsum1 : (fΓ lbl : ℝ) ≤ ∑ w ∈ torComps (torVisWall lbl R N), (fw w lbl : ℝ) := by
      have hnat : fΓ lbl ≤ ∑ w ∈ torComps (torVisWall lbl R N), fw w lbl :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    refine hsum1.trans ?_
    have hsplit : ∑ w ∈ torComps (torVisWall lbl R N), (fw w lbl : ℝ) ≤
        ∑ w ∈ torComps (torVisWall lbl R N),
          ((η / 2) * (w.card : ℝ) + if (η / 2) * (w.card : ℝ) < (fw w lbl : ℝ) then (fw w lbl : ℝ) else 0) := by
      refine Finset.sum_le_sum fun w _ => ?_
      by_cases hbig : (η / 2) * (w.card : ℝ) < (fw w lbl : ℝ)
      · rw [ite_eq_left hbig]; linarith [show 0 ≤ (η / 2) * (w.card : ℝ) by positivity]
      · rw [ite_eq_right hbig, add_zero]; exact not_lt.mp hbig
    refine hsplit.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcards : (∑ w ∈ torComps (torVisWall lbl R N), (w.card : ℝ)) = ((torVisWall lbl R N).card : ℝ) := by
      exact_mod_cast torComps_sum_card (torVisWall lbl R N)
    rw [hcards]
    refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ => ?_)
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, torCompOf_conn hc,
        torVisWall_comp_card_gt hd lbl hR hNν hw⟩
    · by_cases hbig : (η / 2) * (w.card : ℝ) < (fw w lbl : ℝ)
      · rw [ite_eq_left hbig]; exact Nat.cast_nonneg _
      · rw [ite_eq_right hbig]
  -- Bound the tail probability for a single connected w of size k > N
  have hsingle_w (w : Finset (Block d ν)) :
      ∑ lbl : Block d ν → Fin 3, familyProb (labelProb ψ B ζ l r) m lbl *
        (if (η / 2) * (w.card : ℝ) < (fw w lbl : ℝ) then (fw w lbl : ℝ) else 0) ≤
      (((2 * R + 1 : ℕ) : ℝ) ^ d * (w.card : ℝ)) *
        ((2 : ℝ) ^ ((2 * R + 1) ^ d)) ^ w.card * Real.exp (-(η * B / 4) * (w.card : ℝ)) := by
    have hfw_le (lbl) : (fw w lbl : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) ^ d * (w.card : ℝ) := by
      have : fw w lbl ≤ (2 * R + 1) ^ d * w.card :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (hhalo_card w)
      exact_mod_cast this
    -- Every lbl with fw w lbl > (η/2)*w.card belongs to some S ∈ (haloR w).powerset with S.card > (η/2)*w.card
    let BigS := (haloR w).powerset.filter fun S => (η / 2) * (w.card : ℝ) < (S.card : ℝ)
    have hprob_big : ∑ lbl ∈ Finset.univ.filter (fun lbl => (η / 2) * (w.card : ℝ) < (fw w lbl : ℝ)),
          familyProb (labelProb ψ B ζ l r) m lbl ≤
        ((2 : ℝ) ^ ((2 * R + 1) ^ d)) ^ w.card * Real.exp (-(η * B / 4) * (w.card : ℝ)) := by
      have hsub : (Finset.univ.filter fun lbl => (η / 2) * (w.card : ℝ) < (fw w lbl : ℝ)) ⊆
          BigS.biUnion fun S => Finset.univ.filter fun lbl => ∀ b ∈ S, IsFalseLabel ζ l r (m b) (lbl b) := by
        intro lbl hlbl
        set S := (haloR w).filter fun b => IsFalseLabel ζ l r (m b) (lbl b)
        refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.filter_subset _ _), (Finset.mem_filter.mp hlbl).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ lbl, fun b hb => (Finset.mem_filter.mp hb).2⟩⟩
      calc ∑ lbl ∈ Finset.univ.filter (fun lbl => (η / 2) * (w.card : ℝ) < (fw w lbl : ℝ)),
              familyProb (labelProb ψ B ζ l r) m lbl
          ≤ ∑ lbl ∈ BigS.biUnion (fun S => Finset.univ.filter fun lbl => ∀ b ∈ S, IsFalseLabel ζ l r (m b) (lbl b)),
              familyProb (labelProb ψ B ζ l r) m lbl :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hfp_nn _
        _ ≤ ∑ S ∈ BigS, ∑ lbl ∈ Finset.univ.filter (fun lbl => ∀ b ∈ S, IsFalseLabel ζ l r (m b) (lbl b)),
              familyProb (labelProb ψ B ζ l r) m lbl := by
            induction BigS using Finset.induction_on with
            | empty => simp
            | insert S s hS ih =>
              rw [Finset.biUnion_insert, Finset.sum_insert hS]
              have hu := Finset.sum_union_inter
                (s₁ := Finset.univ.filter fun lbl => ∀ b ∈ S, IsFalseLabel ζ l r (m b) (lbl b))
                (s₂ := s.biUnion fun S' => Finset.univ.filter fun lbl => ∀ b ∈ S', IsFalseLabel ζ l r (m b) (lbl b))
                (f := familyProb (labelProb ψ B ζ l r) m)
              have hi : 0 ≤ ∑ lbl ∈ (Finset.univ.filter fun lbl => ∀ b ∈ S, IsFalseLabel ζ l r (m b) (lbl b)) ∩
                  s.biUnion (fun S' => Finset.univ.filter fun lbl => ∀ b ∈ S', IsFalseLabel ζ l r (m b) (lbl b)),
                  familyProb (labelProb ψ B ζ l r) m lbl := Finset.sum_nonneg fun _ _ => hfp_nn _
              linarith
        _ ≤ ∑ _S ∈ BigS, Real.exp (-(η * B / 4) * (w.card : ℝ)) := by
            refine Finset.sum_le_sum fun S hS => (familyProb_all_false_le hψ hB hζ hρ m S).trans ?_
            rw [← Real.exp_nat_mul]
            refine Real.exp_le_exp.mpr ?_
            have hSc : (η / 2) * (w.card : ℝ) < (S.card : ℝ) := (Finset.mem_filter.mp hS).2
            nlinarith
        _ = (BigS.card : ℝ) * Real.exp (-(η * B / 4) * (w.card : ℝ)) := by simp
        _ ≤ ((2 : ℝ) ^ ((2 * R + 1) ^ d)) ^ w.card * Real.exp (-(η * B / 4) * (w.card : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have hcard : BigS.card ≤ (2 ^ ((2 * R + 1) ^ d)) ^ w.card := by
              calc BigS.card ≤ (haloR w).powerset.card := Finset.card_le_card (Finset.filter_subset _ _)
                _ = 2 ^ (haloR w).card := Finset.card_powerset _
                _ ≤ 2 ^ ((2 * R + 1) ^ d * w.card) := Nat.pow_le_pow_right (by norm_num) (hhalo_card w)
                _ = (2 ^ ((2 * R + 1) ^ d)) ^ w.card := by rw [pow_mul]
            exact_mod_cast hcard
    calc ∑ lbl : Block d ν → Fin 3, familyProb (labelProb ψ B ζ l r) m lbl *
            (if (η / 2) * (w.card : ℝ) < (fw w lbl : ℝ) then (fw w lbl : ℝ) else 0)
        = ∑ lbl ∈ Finset.univ.filter (fun lbl => (η / 2) * (w.card : ℝ) < (fw w lbl : ℝ)),
            familyProb (labelProb ψ B ζ l r) m lbl * (fw w lbl : ℝ) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun lbl _ => by split_ifs <;> simp
      _ ≤ ∑ lbl ∈ Finset.univ.filter (fun lbl => (η / 2) * (w.card : ℝ) < (fw w lbl : ℝ)),
            familyProb (labelProb ψ B ζ l r) m lbl * (((2 * R + 1 : ℕ) : ℝ) ^ d * (w.card : ℝ)) :=
          Finset.sum_le_sum fun lbl _ => mul_le_mul_of_nonneg_left (hfw_le lbl) (hfp_nn lbl)
      _ = (((2 * R + 1 : ℕ) : ℝ) ^ d * (w.card : ℝ)) *
            ∑ lbl ∈ Finset.univ.filter (fun lbl => (η / 2) * (w.card : ℝ) < (fw w lbl : ℝ)),
              familyProb (labelProb ψ B ζ l r) m lbl := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ (((2 * R + 1 : ℕ) : ℝ) ^ d * (w.card : ℝ)) *
            (((2 : ℝ) ^ ((2 * R + 1) ^ d)) ^ w.card * Real.exp (-(η * B / 4) * (w.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hprob_big (by positivity)
      _ = _ := by ring
  -- Sum over lbl, swap with w, group by k = w.card ∈ Icc (N+1) (ν^d), apply tor_animal_count!
  have hmain : ∑ lbl : Block d ν → Fin 3, familyProb (labelProb ψ B ζ l r) m lbl * (fΓ lbl : ℝ) ≤
      (η / 2) * (∑ lbl : Block d ν → Fin 3,
        familyProb (labelProb ψ B ζ l r) m lbl * ((torVisWall lbl R N).card : ℝ)) +
      ∑ w ∈ Finset.univ.filter (fun w : Finset (Block d ν) => TorConn w ∧ N < w.card),
        (((2 * R + 1 : ℕ) : ℝ) ^ d * (w.card : ℝ)) *
          ((2 : ℝ) ^ ((2 * R + 1) ^ d)) ^ w.card * Real.exp (-(η * B / 4) * (w.card : ℝ)) := by
    calc _ ≤ ∑ lbl : Block d ν → Fin 3, familyProb (labelProb ψ B ζ l r) m lbl *
            ((η / 2) * ((torVisWall lbl R N).card : ℝ) +
              ∑ w ∈ Finset.univ.filter (fun w : Finset (Block d ν) => TorConn w ∧ N < w.card),
                if (η / 2) * (w.card : ℝ) < (fw w lbl : ℝ) then (fw w lbl : ℝ) else 0) :=
          Finset.sum_le_sum fun lbl _ => mul_le_mul_of_nonneg_left (hfΓ_le lbl) (hfp_nn lbl)
      _ = (η / 2) * (∑ lbl, familyProb (labelProb ψ B ζ l r) m lbl * ((torVisWall lbl R N).card : ℝ)) +
          ∑ w ∈ Finset.univ.filter (fun w : Finset (Block d ν) => TorConn w ∧ N < w.card),
            ∑ lbl, familyProb (labelProb ψ B ζ l r) m lbl *
              (if (η / 2) * (w.card : ℝ) < (fw w lbl : ℝ) then (fw w lbl : ℝ) else 0) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun lbl _ => by ring
          · exact Finset.sum_comm
      _ ≤ _ := add_le_add le_rfl (Finset.sum_le_sum fun w _ => hsingle_w w)
  refine hmain.trans (add_le_add le_rfl ?_)
  -- Group connected sets w with N < w.card by k = w.card ∈ Icc (N + 1) (ν ^ d)
  have hgroup : (Finset.univ.filter fun w : Finset (Block d ν) => TorConn w ∧ N < w.card) =
      (Finset.Icc (N + 1) (ν ^ d)).biUnion fun k =>
        Finset.univ.filter fun w : Finset (Block d ν) => TorConn w ∧ w.card = k := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hwc, hlt⟩
      refine ⟨w.card, ⟨hlt, ?_⟩, hwc, rfl⟩
      calc w.card ≤ (Finset.univ : Finset (Block d ν)).card := Finset.card_le_univ w
        _ = ν ^ d := by simp [Fintype.card_pi, ZMod.card]
    · rintro ⟨k, ⟨hk1, _⟩, hwc, rfl⟩; exact ⟨hwc, hk1⟩
  rw [hgroup, Finset.sum_biUnion (fun k₁ _ k₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 =>
    hne (h1.2.symm.trans h2.2)), Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2.2]]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcnt : (((Finset.univ : Finset (Finset (Block d ν))).filter fun w => TorConn w ∧ w.card = k).card : ℝ) ≤
      (ν : ℝ) ^ d * ((9 : ℝ) ^ d) ^ k := by exact_mod_cast tor_animal_count (d := d) (ν := ν) k
  calc _ ≤ ((ν : ℝ) ^ d * ((9 : ℝ) ^ d) ^ k) *
        ((((2 * R + 1 : ℕ) : ℝ) ^ d * (k : ℝ)) * ((2 : ℝ) ^ ((2 * R + 1) ^ d)) ^ k *
          Real.exp (-(η * B / 4) * (k : ℝ))) :=
        mul_le_mul_of_nonneg_right hcnt (by positivity)
    _ = _ := by ring

/-! ## Lemma 3.11: Entropy of the random partition `P_part` -/

/-- Number of partitions `buildPartition hd lbl hR N cutD` that share a given visible wall set `g`:
at most `2` if `g = ∅`, and at most `2 ^ (3^d * g.card)` if `g ≠ ∅`! -/
lemma partition_fiber_card_le [NeZero ν] (hd : 2 ≤ d) {R N cutD : ℕ} (hR : 1 ≤ R)
    (g : Finset (Block d ν)) :
    ((Finset.univ : Finset (TorPartition d ν)).filter fun P_part =>
      ∃ lbl : Block d ν → Fin 3,
        torVisWall lbl R N = g ∧ buildPartition hd lbl hR N cutD = P_part).card ≤
      2 * (2 ^ (3 ^ d)) ^ g.card := by
  classical
  -- Map each P_part in the fiber to the boolean function on (neighbors of g) recording whether τ b = 1!
  -- Wait: if g = ∅, pick a fixed block 0 : Block d ν; τ is constant on Block d ν so at most 2 values!
  -- If g ≠ ∅, every b ∉ g is connected in gᶜ to a neighbor of g, so τ|_gᶜ is determined by τ on (nb(g) \ g)!
  let nbG : Finset (Block d ν) :=
    if g = ∅ then {0} else Finset.univ.filter fun b => b ∉ g ∧ ∃ c ∈ g, TorNb b c
  have hnbG_card : nbG.card ≤ 1 + 3 ^ d * g.card := by
    by_cases hg : g = ∅
    · simp [nbG, hg]
    · simp only [nbG, ite_eq_right hg]
      have hsub : (Finset.univ.filter fun b : Block d ν => b ∉ g ∧ ∃ c ∈ g, TorNb b c) ⊆
          g.biUnion fun c => (radiusSet d 1).image fun s => c + torProj ν s := by
        intro b hb
        obtain ⟨_, c, hc, hbc⟩ := (Finset.mem_filter.mp hb).2
        obtain ⟨t, htproj, htdist⟩ := exists_lift_dist (torLift c) b
        refine Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image.mpr ⟨t - torLift c, ?_, ?_⟩⟩
        · rw [mem_radius]; intro a
          have h1 := htdist a; rw [torProj_torLift] at h1
          have h2 := torDist_le_iff.mp hbc.2 a
          have hsym : torCoord (b a - c a) = torCoord (c a - b a) := by rw [← neg_sub, torCoord_neg]
          simp only [Pi.sub_apply]; rw [abs_le]; omega
        · funext a; have := congrFun htproj a
          simp only [torProj, Pi.add_apply, Pi.sub_apply] at this ⊢
          rw [← this]; simp [torLift]
      have hrad1 : (radiusSet d 1).card = 3 ^ d := by
        simp [radiusSet, Pi.card_Icc, Int.card_Icc]
      calc _ ≤ (g.biUnion fun c => (radiusSet d 1).image fun s => c + torProj ν s).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ c ∈ g, ((radiusSet d 1).image fun s => c + torProj ν s).card := Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ g, 3 ^ d := Finset.sum_le_sum fun c _ => Finset.card_image_le.trans_eq hrad1
        _ = 3 ^ d * g.card := by simp [mul_comm]
        _ ≤ 1 + 3 ^ d * g.card := Nat.le_add_left _ _
  -- Inject the fiber into (nbG → Bool) via P_part ↦ fun b => decide (b.val ∈ P_part.A1)!
  let sig : TorPartition d ν → (↥nbG → Bool) := fun P_part b => decide (b.val ∈ P_part.A1)
  have hinj : Set.InjOn sig
      ((Finset.univ : Finset (TorPartition d ν)).filter fun P_part =>
        ∃ lbl : Block d ν → Fin 3,
          torVisWall lbl R N = g ∧ buildPartition hd lbl hR N cutD = P_part : Set (TorPartition d ν)) := by
    intro P_part₁ h1 P_part₂ h2 hsig
    obtain ⟨lbl₁, hg1, rfl⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨lbl₂, hg2, rfl⟩ := (Finset.mem_filter.mp h2).2
    have hspec1 := (tor_domain_types hd lbl₁ hR N).2.choose_spec
    have hspec2 := (tor_domain_types hd lbl₂ hR N).2.choose_spec
    -- Show torType lbl₁ = torType lbl₂ on all b ∉ g!
    have hτ_on_nb : ∀ b ∈ nbG, torType hd lbl₁ hR N b = torType hd lbl₂ hR N b := by
      intro b hb
      have hb_notg : b ∉ g := by
        by_cases hg : g = ∅
        · simp [hg]
        · simp only [nbG, ite_eq_right hg, Finset.mem_filter] at hb; exact hb.2.1
      have h12_1 : torType hd lbl₁ hR N b = 1 ∨ torType hd lbl₁ hR N b = 2 := by
        rw [torType_eq_choose hd lbl₁ hR N (hg1 ▸ hb_notg)]; exact hspec1.1 b (hg1 ▸ hb_notg)
      have h12_2 : torType hd lbl₂ hR N b = 1 ∨ torType hd lbl₂ hR N b = 2 := by
        rw [torType_eq_choose hd lbl₂ hR N (hg2 ▸ hb_notg)]; exact hspec2.1 b (hg2 ▸ hb_notg)
      have hdec := congrFun hsig ⟨b, hb⟩
      simp only [sig, decide_eq_decide, buildPartition, Finset.mem_filter, Finset.mem_univ,
        true_and, hg1, hg2, hb_notg, not_false_eq_true, false_and, or_false] at hdec
      rcases h12_1 with h | h <;> rcases h12_2 with h' | h' <;> simp_all
    have hτ_all : ∀ b ∉ g, torType hd lbl₁ hR N b = torType hd lbl₂ hR N b := by
      by_cases hg : g = ∅
      · -- g = ∅: walk from b to 0 in univ = gᶜ!
        have hstep : ∀ k (b : Block d ν), torDist b 0 = k →
            torType hd lbl₁ hR N b = torType hd lbl₂ hR N b := by
          intro k
          induction k with
          | zero =>
            intro b h0
            rw [torDist_eq_zero.mp h0]
            exact hτ_on_nb 0 (by simp [nbG, hg])
          | succ k ih =>
            intro b hk
            have hne : b ≠ 0 := fun h => by rw [h, torDist_self] at hk; omega
            obtain ⟨b1, hnb, hst⟩ := exists_tor_step hne
            have h1' := hspec1.2.2.1 b b1 (by simp [hg1, hg]) (by simp [hg1, hg]) hnb
            have h2' := hspec2.2.2.1 b b1 (by simp [hg2, hg]) (by simp [hg2, hg]) hnb
            have hrec := ih b1 (by omega)
            rw [torType_eq_choose hd lbl₁ hR N (by simp [hg1, hg]),
              torType_eq_choose hd lbl₂ hR N (by simp [hg2, hg])]
            rw [torType_eq_choose hd lbl₁ hR N (by simp [hg1, hg]),
              torType_eq_choose hd lbl₂ hR N (by simp [hg2, hg])] at hrec
            omega
        intro b _; exact hstep (torDist b 0) b rfl
      · -- g ≠ ∅: walk from b ∉ g toward any c ∈ g until hitting a neighbor in nbG!
        obtain ⟨c₀, hc0⟩ := Finset.nonempty_iff_ne_empty.mpr hg
        have hstep : ∀ k (b : Block d ν), b ∉ g → (∃ c ∈ g, torDist b c = k) →
            torType hd lbl₁ hR N b = torType hd lbl₂ hR N b := by
          intro k
          induction k using Nat.strong_induction_on with
          | ind k ih =>
            intro b hb ⟨c, hc, hbc⟩
            have hne : b ≠ c := by rintro rfl; exact hb hc
            obtain ⟨b1, hnb, hst⟩ := exists_tor_step hne
            by_cases hb1 : b1 ∈ g
            · exact hτ_on_nb b (by
                simp only [nbG, ite_eq_right hg, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hb, b1, hb1, hnb⟩)
            · have h1' := hspec1.2.2.1 b b1 (hg1 ▸ hb) (hg1 ▸ hb1) hnb
              have h2' := hspec2.2.2.1 b b1 (hg2 ▸ hb) (hg2 ▸ hb1) hnb
              have hrec := ih (torDist b1 c) (by omega) b1 hb1 ⟨c, hc, rfl⟩
              rw [torType_eq_choose hd lbl₁ hR N (hg1 ▸ hb),
                torType_eq_choose hd lbl₂ hR N (hg2 ▸ hb)]
              rw [torType_eq_choose hd lbl₁ hR N (hg1 ▸ hb1),
                torType_eq_choose hd lbl₂ hR N (hg2 ▸ hb1)] at hrec
              omega
        intro b hb; exact hstep (torDist b c₀) b hb ⟨c₀, hc0, rfl⟩
    -- Since torVisWall and torType outside g agree, buildPartition agrees!
    unfold buildPartition
    have hA1 : (Finset.univ.filter fun b =>
        (b ∉ torVisWall lbl₁ R N ∧ torType hd lbl₁ hR N b = 1) ∨
        (b ∈ torVisWall lbl₁ R N ∧ wallDepth (torVisWall lbl₁ R N) b ≤ cutD ∧
          ∃ c ∉ torVisWall lbl₁ R N, torType hd lbl₁ hR N c = 1 ∧ torDist b c ≤ R)) =
        (Finset.univ.filter fun b =>
        (b ∉ torVisWall lbl₂ R N ∧ torType hd lbl₂ hR N b = 1) ∨
        (b ∈ torVisWall lbl₂ R N ∧ wallDepth (torVisWall lbl₂ R N) b ≤ cutD ∧
          ∃ c ∉ torVisWall lbl₂ R N, torType hd lbl₂ hR N c = 1 ∧ torDist b c ≤ R)) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hg1, hg2]
      constructor <;> rintro (⟨h1', h2'⟩ | ⟨h1', h2', c, hc, htc, hdc⟩)
      · exact Or.inl ⟨h1', (hτ_all b h1').symm.trans h2'⟩
      · exact Or.inr ⟨h1', h2', c, hc, (hτ_all c hc).symm.trans htc, hdc⟩
      · exact Or.inl ⟨h1', (hτ_all b h1').trans h2'⟩
      · exact Or.inr ⟨h1', h2', c, hc, (hτ_all c hc).trans htc, hdc⟩
    have hA2 : (Finset.univ.filter fun b =>
        (b ∉ torVisWall lbl₁ R N ∧ torType hd lbl₁ hR N b = 2) ∨
        (b ∈ torVisWall lbl₁ R N ∧ wallDepth (torVisWall lbl₁ R N) b ≤ cutD ∧
          ∃ c ∉ torVisWall lbl₁ R N, torType hd lbl₁ hR N c = 2 ∧ torDist b c ≤ R)) =
        (Finset.univ.filter fun b =>
        (b ∉ torVisWall lbl₂ R N ∧ torType hd lbl₂ hR N b = 2) ∨
        (b ∈ torVisWall lbl₂ R N ∧ wallDepth (torVisWall lbl₂ R N) b ≤ cutD ∧
          ∃ c ∉ torVisWall lbl₂ R N, torType hd lbl₂ hR N c = 2 ∧ torDist b c ≤ R)) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hg1, hg2]
      constructor <;> rintro (⟨h1', h2'⟩ | ⟨h1', h2', c, hc, htc, hdc⟩)
      · exact Or.inl ⟨h1', (hτ_all b h1').symm.trans h2'⟩
      · exact Or.inr ⟨h1', h2', c, hc, (hτ_all c hc).symm.trans htc, hdc⟩
      · exact Or.inl ⟨h1', (hτ_all b h1').trans h2'⟩
      · exact Or.inr ⟨h1', h2', c, hc, (hτ_all c hc).trans htc, hdc⟩
    dsimp only; rw [hA1, hA2]
  calc _ = ((Finset.univ.filter fun P_part => ∃ lbl, torVisWall lbl R N = g ∧
            buildPartition hd lbl hR N cutD = P_part).image sig).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (↥nbG → Bool)).card := Finset.card_le_univ _
    _ = 2 ^ nbG.card := by simp
    _ ≤ 2 ^ (1 + 3 ^ d * g.card) := Nat.pow_le_pow_right (by norm_num) hnbG_card
    _ = 2 * (2 ^ (3 ^ d)) ^ g.card := by rw [pow_add, pow_one, pow_mul]

/-- **Lemma 3.11 (Entropy of the partition)** for any probability law `w` on labelings
`Block d ν → Fin 3`:
`H(P_part) ≤ (C_k + 1 + 3^d * log 2) * E[|Γ|] + log 2 + ν^d * ∑_{k=N+1}^{ν^d} (9^d)^k * (1 + C_k * k) * exp(-C_k * k)`. -/
theorem tor_partition_entropy [NeZero ν] (hd : 2 ≤ d) {R N cutD : ℕ}
    (hR : 1 ≤ R) (hNν : 2 * N + 2 < ν)
    (w : (Block d ν → Fin 3) → ℝ) (hw : ∀ lbl, 0 ≤ w lbl) (htot : ∑ lbl, w lbl = 1)
    {C_k : ℝ} (hCk : 0 < C_k) :
    let P_P_part : TorPartition d ν → ℝ := fun P_part =>
      ∑ lbl ∈ Finset.univ.filter (fun lbl => buildPartition hd lbl hR N cutD = P_part), w lbl
    ∑ P_part : TorPartition d ν, Real.negMulLog (P_P_part P_part) ≤
      (C_k + 1 + (3 : ℝ) ^ d * Real.log 2) *
        (∑ lbl, w lbl * ((torVisWall lbl R N).card : ℝ)) +
      Real.log 2 +
      (ν : ℝ) ^ d * ∑ k ∈ Finset.Icc (N + 1) (ν ^ d),
        ((9 : ℝ) ^ d) ^ k * (1 + C_k * (k : ℝ)) * Real.exp (-C_k * (k : ℝ)) := by
  classical
  intro P_P_part
  -- Step 1: Lift to pairs (P_part, g) where P_pair (P_part, g) = ∑_{buildPartition = P_part ∧ torVisWall = g} w lbl
  let P_pair : TorPartition d ν × Finset (Block d ν) → ℝ := fun p =>
    ∑ lbl ∈ Finset.univ.filter (fun lbl => buildPartition hd lbl hR N cutD = p.1 ∧ torVisWall lbl R N = p.2), w lbl
  let P_Γ : Finset (Block d ν) → ℝ := fun g =>
    ∑ lbl ∈ Finset.univ.filter (fun lbl => torVisWall lbl R N = g), w lbl
  have hPpair_nn (p) : 0 ≤ P_pair p := Finset.sum_nonneg fun _ _ => hw _
  have hPΓ_nn (g) : 0 ≤ P_Γ g := Finset.sum_nonneg fun _ _ => hw _
  have hP_le_pair : ∑ P_part : TorPartition d ν, Real.negMulLog (P_P_part P_part) ≤
      ∑ p : TorPartition d ν × Finset (Block d ν), Real.negMulLog (P_pair p) := by
    -- negMulLog (∑_g P_pair (P_part, g)) ≤ ∑_g negMulLog (P_pair (P_part, g)) since -x log x is subadditive on [0, 1]!
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun P_part _ => ?_
    have hsum_g : ∑ g : Finset (Block d ν), P_pair (P_part, g) = P_P_part P_part := by
      unfold P_pair P_P_part
      rw [← Finset.sum_biUnion (fun g₁ _ g₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 =>
        hne (h1.2.symm.trans h2.2))]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext lbl; simp
    rw [← hsum_g]
    have hle1 : ∑ g : Finset (Block d ν), P_pair (P_part, g) ≤ 1 := by
      rw [hsum_g, ← htot]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hw _
    have hterm (g : Finset (Block d ν)) :
        -(P_pair (P_part, g) * Real.log (∑ g' : Finset (Block d ν), P_pair (P_part, g'))) ≤
          Real.negMulLog (P_pair (P_part, g)) := by
      rcases (hPpair_nn (P_part, g)).eq_or_lt with hz | hpos
      · simp [← hz]
      · have hle_sum : P_pair (P_part, g) ≤ ∑ g', P_pair (P_part, g') :=
          Finset.single_le_sum (fun g' _ => hPpair_nn (P_part, g')) (Finset.mem_univ g)
        have hlog : Real.log (P_pair (P_part, g)) ≤ Real.log (∑ g', P_pair (P_part, g')) :=
          Real.log_le_log hpos hle_sum
        rw [Real.negMulLog]
        nlinarith
    have hcalc := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => hterm g
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at hcalc
    rw [Real.negMulLog]; linarith
  -- Step 2: Apply entropy_fiber_bound on the supported pairs A = {p | ∃ lbl, build = p.1 ∧ vis = p.2}
  let Sup := (Finset.univ : Finset (TorPartition d ν × Finset (Block d ν))).filter fun p =>
    ∃ lbl : Block d ν → Fin 3, buildPartition hd lbl hR N cutD = p.1 ∧ torVisWall lbl R N = p.2
  have hSup_sum : ∑ p : TorPartition d ν × Finset (Block d ν), Real.negMulLog (P_pair p) =
      ∑ p : ↥Sup, Real.negMulLog (P_pair p.val) := by
    rw [Finset.sum_coe_sort Sup (fun p => Real.negMulLog (P_pair p))]
    symm
    refine Finset.sum_subset (Finset.subset_univ Sup) fun p _ hp => ?_
    have h0 : P_pair p = 0 := Finset.sum_eq_zero fun lbl hlbl => by
      exfalso; exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, lbl, (Finset.mem_filter.mp hlbl).2⟩)
    rw [h0, Real.negMulLog_zero]
  have hfiber_M (g : Finset (Block d ν)) :
      ((Finset.univ.filter fun p : ↥Sup => p.val.2 = g).card : ℝ) ≤
        2 * ((2 : ℝ) ^ (3 ^ d)) ^ g.card := by
    have hcard : (Finset.univ.filter fun p : ↥Sup => p.val.2 = g).card ≤
        ((Finset.univ : Finset (TorPartition d ν)).filter fun P_part =>
          ∃ lbl : Block d ν → Fin 3, torVisWall lbl R N = g ∧ buildPartition hd lbl hR N cutD = P_part).card := by
      let f : ↥Sup → TorPartition d ν := fun p => p.val.1
      have hinj : Set.InjOn f (Finset.univ.filter fun p : ↥Sup => p.val.2 = g : Set ↥Sup) := by
        intro p₁ hp1 p₂ hp2 heq
        have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hp2).2
        exact Subtype.ext (Prod.ext heq (h1.trans h2.symm))
      rw [← Finset.card_image_of_injOn hinj]
      refine Finset.card_le_card fun P_part hP_part => ?_
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hP_part
      have hpg := (Finset.mem_filter.mp hp).2
      obtain ⟨lbl, h1, h2⟩ := (Finset.mem_filter.mp p.property).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lbl, h2.trans hpg, h1⟩
    exact_mod_cast hcard.trans (partition_fiber_card_le hd hR g)
  have hstep2 := entropy_fiber_bound (fun p : ↥Sup => P_pair p.val) (fun p => hPpair_nn p.val)
    (fun p : ↥Sup => p.val.2) (fun g => 2 * ((2 : ℝ) ^ (3 ^ d)) ^ g.card) hfiber_M
    (fun g => by positivity)
  have hmarg_g (g : Finset (Block d ν)) :
      ∑ p ∈ Finset.univ.filter (fun p : ↥Sup => p.val.2 = g), P_pair p.val = P_Γ g := by
    have h1 : ∑ p ∈ Finset.univ.filter (fun p : ↥Sup => p.val.2 = g), P_pair p.val =
        ∑ p ∈ Finset.univ.filter (fun p : TorPartition d ν × Finset (Block d ν) => p.2 = g), P_pair p := by
      have hcoe : ∑ p ∈ Finset.univ.filter (fun p : ↥Sup => p.val.2 = g), P_pair p.val =
          ∑ p ∈ Sup.filter (fun p => p.2 = g), P_pair p := by
        refine Finset.sum_bij (fun p _ => p.val) (fun p hp => Finset.mem_filter.mpr ⟨p.property, (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩) (fun _ _ => rfl)
      rw [hcoe]
      refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _)) fun p hp hnot => ?_
      have hnotSup : p ∉ Sup := fun hs => hnot (Finset.mem_filter.mpr ⟨hs, (Finset.mem_filter.mp hp).2⟩)
      exact Finset.sum_eq_zero fun lbl hlbl => by
        exfalso; exact hnotSup (Finset.mem_filter.mpr ⟨Finset.mem_univ p, lbl, (Finset.mem_filter.mp hlbl).2⟩)
    rw [h1]
    unfold P_pair P_Γ
    rw [← Finset.sum_biUnion (fun p₁ _ p₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 =>
      hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)))]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext lbl
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨p, hpg, _, h2⟩ => h2.trans hpg, fun hg => ⟨(buildPartition hd lbl hR N cutD, g), rfl, rfl, hg⟩⟩
  simp_rw [hmarg_g] at hstep2
  -- Simplify ∑ g, P_Γ g * log (2 * (2^(3^d))^g.card) = log 2 + 3^d * log 2 * E[|Γ|]
  have hlog_sum : ∑ g : Finset (Block d ν), P_Γ g * Real.log (2 * ((2 : ℝ) ^ (3 ^ d)) ^ g.card) =
      Real.log 2 + (3 : ℝ) ^ d * Real.log 2 * ∑ lbl, w lbl * ((torVisWall lbl R N).card : ℝ) := by
    have hlog_g (g : Finset (Block d ν)) :
        Real.log (2 * ((2 : ℝ) ^ (3 ^ d)) ^ g.card) =
          Real.log 2 + (3 : ℝ) ^ d * Real.log 2 * (g.card : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    simp_rw [hlog_g, mul_add, Finset.sum_add_distrib]
    have hPΓ_tot : ∑ g : Finset (Block d ν), P_Γ g = 1 := by
      unfold P_Γ
      rw [← Finset.sum_biUnion (fun g₁ _ g₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 =>
        hne (h1.symm.trans h2))]
      convert htot
      ext lbl; simp
    have hPΓ_card' : ∑ g : Finset (Block d ν), P_Γ g * ((3 : ℝ) ^ d * Real.log 2 * (g.card : ℝ)) =
        (3 : ℝ) ^ d * Real.log 2 * ∑ lbl, w lbl * ((torVisWall lbl R N).card : ℝ) := by
      have h1 : ∀ g : Finset (Block d ν),
          P_Γ g * ((3 : ℝ) ^ d * Real.log 2 * (g.card : ℝ)) =
          (3 : ℝ) ^ d * Real.log 2 * ∑ lbl ∈ Finset.univ.filter (fun lbl => torVisWall lbl R N = g),
            w lbl * ((torVisWall lbl R N).card : ℝ) := fun g => by
        unfold P_Γ
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun lbl hlbl => ?_
        rw [(Finset.mem_filter.mp hlbl).2]; ring
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_biUnion (fun g₁ _ g₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 =>
        hne (h1.symm.trans h2))]
      refine Finset.sum_congr (by ext lbl; simp) fun _ _ => rfl
    rw [← Finset.sum_mul, hPΓ_tot, one_mul, hPΓ_card']
  -- Step 3: Bound H(Γ) using entropy_prod_le on connected components of size > N!
  let ValidG := (Finset.univ : Finset (Finset (Block d ν))).filter fun g =>
    ∃ lbl : Block d ν → Fin 3, torVisWall lbl R N = g
  let BigC := (Finset.univ : Finset (Finset (Block d ν))).filter fun c => TorConn c ∧ N < c.card
  let X : ↥ValidG → ↥BigC → Bool := fun g c => decide (c.val ∈ torComps g.val)
  have hX_inj : Function.Injective X := by
    intro g₁ g₂ heq
    apply Subtype.ext
    rw [← torComps_biUnion g₁.val, ← torComps_biUnion g₂.val]
    congr 1
    ext c
    have hc_big : ∀ g : ↥ValidG, c ∈ torComps g.val → c ∈ BigC := fun g hc => by
      obtain ⟨lbl, hlbl⟩ := (Finset.mem_filter.mp g.property).2
      rw [← hlbl] at hc
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, torCompOf_conn hb,
        torVisWall_comp_card_gt hd lbl hR hNν hc⟩
    constructor
    · intro hc1
      have hcb := hc_big g₁ hc1
      have h1 := congrFun heq ⟨c, hcb⟩
      simp only [X, decide_eq_decide] at h1
      exact h1.mp hc1
    · intro hc2
      have hcb := hc_big g₂ hc2
      have h1 := congrFun heq ⟨c, hcb⟩
      simp only [X, decide_eq_decide] at h1
      exact h1.mpr hc2
  have hPΓ_valid_tot : ∑ g : ↥ValidG, P_Γ g.val = 1 := by
    rw [Finset.sum_coe_sort]
    have h1 : ∑ g ∈ ValidG, P_Γ g = ∑ g : Finset (Block d ν), P_Γ g :=
      Finset.sum_subset (Finset.subset_univ _) fun g _ hg => Finset.sum_eq_zero fun lbl hlbl =>
        absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ g, lbl, (Finset.mem_filter.mp hlbl).2⟩) hg
    rw [h1]
    unfold P_Γ
    rw [← Finset.sum_biUnion (fun g₁ _ g₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 =>
      hne (h1.symm.trans h2))]
    convert htot; ext lbl; simp
  have hHΓ_eq : ∑ g : Finset (Block d ν), Real.negMulLog (P_Γ g) =
      ∑ g : ↥ValidG, Real.negMulLog (P_Γ g.val) := by
    rw [Finset.sum_coe_sort ValidG (fun g => Real.negMulLog (P_Γ g))]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun g _ hg => ?_
    have h0 : P_Γ g = 0 := Finset.sum_eq_zero fun lbl hlbl =>
      absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ g, lbl, (Finset.mem_filter.mp hlbl).2⟩) hg
    rw [h0, Real.negMulLog_zero]
  have hprod := entropy_prod_le (fun g : ↥ValidG => P_Γ g.val) (fun g => hPΓ_nn g.val)
    hPΓ_valid_tot X hX_inj
  -- Bound each binary entropy term by splitting at p_c ≥ exp(-C_k * c.card) vs < exp(-C_k * c.card)
  let pc (c : ↥BigC) : ℝ := ∑ g ∈ Finset.univ.filter (fun g : ↥ValidG => X g c = true), P_Γ g.val
  have hpc_compl (c : ↥BigC) :
      ∑ g ∈ Finset.univ.filter (fun g : ↥ValidG => X g c = false), P_Γ g.val = 1 - pc c := by
    have hsum : pc c + ∑ g ∈ Finset.univ.filter (fun g : ↥ValidG => X g c = false), P_Γ g.val = 1 := by
      unfold pc
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2)]
      convert hPΓ_valid_tot; ext g; simp
    linarith
  have hpc_bounds (c : ↥BigC) : 0 ≤ pc c ∧ pc c ≤ 1 := by
    refine ⟨Finset.sum_nonneg fun g _ => hPΓ_nn g.val, ?_⟩
    rw [← hPΓ_valid_tot]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun g _ _ => hPΓ_nn g.val
  have hpc_term (c : ↥BigC) :
      Real.negMulLog (pc c) + Real.negMulLog (1 - pc c) ≤
        (1 + C_k) * (pc c * (c.val.card : ℝ)) +
          (1 + C_k * (c.val.card : ℝ)) * Real.exp (-C_k * (c.val.card : ℝ)) := by
    refine (bin_entropy_le (hpc_bounds c).1 (hpc_bounds c).2).trans ?_
    by_cases hz : pc c = 0
    · rw [ite_eq_left hz, hz, zero_mul, mul_zero, zero_add]
      positivity
    · rw [ite_eq_right hz]
      have hpos : 0 < pc c := lt_of_le_of_ne (hpc_bounds c).1 (Ne.symm hz)
      have hc1 : (1 : ℝ) ≤ (c.val.card : ℝ) := by
        have := (Finset.mem_filter.mp c.property).2.2; exact_mod_cast (by omega : 1 ≤ c.val.card)
      by_cases hbig : Real.exp (-C_k * (c.val.card : ℝ)) ≤ pc c
      · have hlog : Real.log (1 / pc c) ≤ C_k * (c.val.card : ℝ) := by
          rw [one_div, Real.log_inv]
          have := Real.log_le_log (Real.exp_pos _) hbig
          rw [Real.log_exp] at this; linarith
        have h1 : pc c * (1 + Real.log (1 / pc c)) ≤ (1 + C_k) * (pc c * (c.val.card : ℝ)) := by
          have h2 : pc c * (1 + Real.log (1 / pc c)) ≤ pc c * (1 + C_k * (c.val.card : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hpos.le
          nlinarith
        have hnn : 0 ≤ (1 + C_k * (c.val.card : ℝ)) * Real.exp (-C_k * (c.val.card : ℝ)) := by positivity
        linarith
      · push Not at hbig
        have hexp_le1 : Real.exp (-C_k * (c.val.card : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        have hmono := entropy_env_mono hpos hbig.le hexp_le1
        have hlog_exp : Real.log (1 / Real.exp (-C_k * (c.val.card : ℝ))) = C_k * (c.val.card : ℝ) := by
          rw [one_div, Real.log_inv, Real.log_exp]; ring
        rw [hlog_exp] at hmono
        have hnn : 0 ≤ (1 + C_k) * (pc c * (c.val.card : ℝ)) := by positivity
        linarith
  -- Sum pc c * c.card = E[|Γ|]!
  have hsum_pc : ∑ c : ↥BigC, pc c * (c.val.card : ℝ) =
      ∑ lbl, w lbl * ((torVisWall lbl R N).card : ℝ) := by
    have h1 : ∑ c : ↥BigC, pc c * (c.val.card : ℝ) =
        ∑ g : ↥ValidG, P_Γ g.val * (g.val.card : ℝ) := by
      have hstep : ∑ c : ↥BigC, pc c * (c.val.card : ℝ) =
          ∑ c : ↥BigC, ∑ g : ↥ValidG, if X g c = true then P_Γ g.val * (c.val.card : ℝ) else 0 :=
        Finset.sum_congr rfl fun c _ => by
          unfold pc; rw [Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun g _ => by split_ifs <;> simp
      rw [hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hpull : ∑ c : ↥BigC, (if X g c = true then P_Γ g.val * (c.val.card : ℝ) else 0) =
          P_Γ g.val * ∑ c : ↥BigC, if X g c = true then (c.val.card : ℝ) else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
      rw [hpull]
      congr 1
      have hsub : torComps g.val ⊆ BigC := fun c hc => by
        obtain ⟨lbl, hlbl⟩ := (Finset.mem_filter.mp g.property).2
        rw [← hlbl] at hc
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, torCompOf_conn hb,
          torVisWall_comp_card_gt hd lbl hR hNν hc⟩
      have h2 : ∑ c : ↥BigC, (if X g c = true then (c.val.card : ℝ) else 0) =
          ∑ c ∈ torComps g.val, (c.card : ℝ) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun c _ => c.val)
          (fun c hc => by
            have := (Finset.mem_filter.mp hc).2
            simpa [X] using this)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun c hc => ⟨⟨c, hsub hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [X, hc]⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [h2]
      exact_mod_cast torComps_sum_card g.val
    rw [h1, Finset.sum_coe_sort ValidG (fun g => P_Γ g * (g.card : ℝ))]
    have h2 : ∑ g ∈ ValidG, P_Γ g * (g.card : ℝ) =
        ∑ g : Finset (Block d ν), P_Γ g * (g.card : ℝ) :=
      Finset.sum_subset (Finset.subset_univ _) fun g _ hg => by
        have h0 : P_Γ g = 0 := Finset.sum_eq_zero fun lbl hlbl =>
          absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ g, lbl, (Finset.mem_filter.mp hlbl).2⟩) hg
        simp [h0]
    rw [h2]
    have h3 : ∀ g : Finset (Block d ν), P_Γ g * (g.card : ℝ) =
        ∑ lbl ∈ Finset.univ.filter (fun lbl => torVisWall lbl R N = g),
          w lbl * ((torVisWall lbl R N).card : ℝ) := fun g => by
      unfold P_Γ; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun lbl hlbl => by rw [(Finset.mem_filter.mp hlbl).2]
    simp_rw [h3]
    rw [← Finset.sum_biUnion (fun g₁ _ g₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 =>
      hne (h1.symm.trans h2))]
    refine Finset.sum_congr (by ext lbl; simp) fun _ _ => rfl
  -- Group tail over k = c.card ∈ Icc (N+1) (ν^d) using tor_animal_count!
  have htail : ∑ c : ↥BigC, (1 + C_k * (c.val.card : ℝ)) * Real.exp (-C_k * (c.val.card : ℝ)) ≤
      (ν : ℝ) ^ d * ∑ k ∈ Finset.Icc (N + 1) (ν ^ d),
        ((9 : ℝ) ^ d) ^ k * (1 + C_k * (k : ℝ)) * Real.exp (-C_k * (k : ℝ)) := by
    rw [Finset.sum_coe_sort BigC (fun c => (1 + C_k * (c.card : ℝ)) * Real.exp (-C_k * (c.card : ℝ)))]
    have hgroup : BigC = (Finset.Icc (N + 1) (ν ^ d)).biUnion fun k =>
        Finset.univ.filter fun c : Finset (Block d ν) => TorConn c ∧ c.card = k := by
      ext c
      simp only [BigC, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨hc, hlt⟩
        refine ⟨c.card, ⟨hlt, ?_⟩, hc, rfl⟩
        calc c.card ≤ (Finset.univ : Finset (Block d ν)).card := Finset.card_le_univ c
          _ = ν ^ d := by simp [Fintype.card_pi, ZMod.card]
      · rintro ⟨k, ⟨hk1, _⟩, hc, rfl⟩; exact ⟨hc, hk1⟩
    rw [hgroup, Finset.sum_biUnion (fun k₁ _ k₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 =>
      hne (h1.2.symm.trans h2.2)), Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2.2]]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hcnt : (((Finset.univ : Finset (Finset (Block d ν))).filter fun c => TorConn c ∧ c.card = k).card : ℝ) ≤
        (ν : ℝ) ^ d * ((9 : ℝ) ^ d) ^ k := by exact_mod_cast tor_animal_count (d := d) (ν := ν) k
    calc _ ≤ ((ν : ℝ) ^ d * ((9 : ℝ) ^ d) ^ k) * ((1 + C_k * (k : ℝ)) * Real.exp (-C_k * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hcnt (by positivity)
      _ = _ := by ring
  -- Combine Steps 1, 2, 3!
  have hHΓ_le : ∑ g : Finset (Block d ν), Real.negMulLog (P_Γ g) ≤
      (1 + C_k) * (∑ lbl, w lbl * ((torVisWall lbl R N).card : ℝ)) +
      (ν : ℝ) ^ d * ∑ k ∈ Finset.Icc (N + 1) (ν ^ d),
        ((9 : ℝ) ^ d) ^ k * (1 + C_k * (k : ℝ)) * Real.exp (-C_k * (k : ℝ)) := by
    rw [hHΓ_eq]
    refine hprod.trans ?_
    simp_rw [show ∀ c : ↥BigC, (∑ a ∈ Finset.univ.filter (fun a : ↥ValidG => X a c = true), P_Γ a.val) = pc c from fun _ => rfl,
      hpc_compl]
    calc ∑ c : ↥BigC, (Real.negMulLog (pc c) + Real.negMulLog (1 - pc c))
        ≤ ∑ c : ↥BigC, ((1 + C_k) * (pc c * (c.val.card : ℝ)) +
            (1 + C_k * (c.val.card : ℝ)) * Real.exp (-C_k * (c.val.card : ℝ))) :=
          Finset.sum_le_sum fun c _ => hpc_term c
      _ = (1 + C_k) * (∑ c : ↥BigC, pc c * (c.val.card : ℝ)) +
          ∑ c : ↥BigC, (1 + C_k * (c.val.card : ℝ)) * Real.exp (-C_k * (c.val.card : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := by rw [hsum_pc]; exact add_le_add le_rfl htail
  rw [hSup_sum] at hP_le_pair
  have hcomb := hP_le_pair.trans hstep2
  rw [hlog_sum] at hcomb
  linarith

end QuantumVDW.TwoPhase
