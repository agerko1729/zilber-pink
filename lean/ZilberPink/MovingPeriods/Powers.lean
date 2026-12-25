import ZilberPink.BKUAnchorSlots
import ZilberPink.MovingPeriods.Criterion

/-!
# Optimal points under a change of level

Passing to a dominant finite-fiber model preserves dimension on
every irreducible input. A lift of an optimal point is therefore
optimal, and the lifts of a dense set are dense. Dominance also
preserves the monodromy Lie algebra.
-/

namespace ZilberPink.Coordinates.NeatPower

open Set Function RankSections WeightedVariation
noncomputable section

variable {A B : ModelObj} {r : ℕ} {f : A.X → B.X}

theorem dense_optimal_pullback (V : Variation B.M r) (hf : A.M.RegularInCharts B.M f)
    (hd : DenseRange f) (hfin : ∀ y, (f ⁻¹' {y}).Finite)
    (h : Dense (optimalPoints V (whole B.X))) :
    Dense (optimalPoints (V.pullback hf) (whole A.X)) := by
  let H := optimalPoints V (whole B.X)
  have hh : Dense (f ⁻¹' H) := by
    have h₁ : H ⊆ (hf.imageClosure (whole A.X) : Set B.X) := by
      rw [hf.imageClosure_whole hd]
      exact subset_univ _
    have he := hf.closure_preimage_dense (whole A.X) h₁ (fun x _ => h x)
    change closure (univ ∩ f ⁻¹' H) = univ at he
    rw [univ_inter] at he
    exact dense_iff_closure_eq.mpr he
  refine hh.mono ?_
  intro x hx
  refine ⟨le_whole _, fun Y _ hY => ?_⟩
  have he := hf.sdim_imageClosure_of_finite_fibers hfin Y
  have hle : point (f x) ≤ hf.imageClosure Y :=
    singleton_subset_iff.mpr (subset_closure (mem_image_of_mem _ (hY.le rfl)))
  have hlt : sdim (point (f x)) < sdim (hf.imageClosure Y) := by
    rw [he, B.point_dim, ← A.point_dim x]
    exact sdim_strictMono A.smooth.1 hY
  have ht := hx.2 _ (le_whole _) (lt_of_le_of_ne hle (ne_of_apply_ne sdim hlt.ne))
  rw [Variation.source_defect_point, Variation.source_defect_sdim, he] at ht
  rw [Variation.source_defect_point, Variation.source_defect_sdim, (V.pullback_ranks hf B.smooth Y).2]
  exact ht

theorem moving_pullback (W : WeightedVariation B.M 0) {z : B.X}
    (h : ArithmeticSamples.Moving W z) (hf : A.M.RegularInCharts B.M f)
    (hd : DenseRange f) (hfin : ∀ y, (f ⁻¹' {y}).Finite) (x : A.X) :
    ArithmeticSamples.Moving (pullback hf W) x := by
  obtain ⟨hF, hD, hI, hr, hdim, ha, hp⟩ := h
  have he : sdim (whole A.X) = sdim (whole B.X) := by
    rw [← hf.sdim_imageClosure_of_finite_fibers hfin, hf.imageClosure_whole hd]
  refine ⟨(W.V.pullback_fullMonodromyLie_iff_of_dense hf hd x).mpr (hF.at_point _), ?_, ?_,
    hr, he.symm ▸ hdim, ?_, ?_⟩
  · intro y
    change (W.V.pullback hf).monodromyDimension y = W.r
    rw [Variation.monodromyDimension, W.V.pullback_monodromy_lie_of_dense hf hd y]
    exact hD _
  · change (W.V.pullback hf).NoMonodromyInvariants x
    rw [Variation.NoMonodromyInvariants, W.V.pullback_monodromy_lie_of_dense hf hd x]
    exact hI.at_point _
  · change sdim (whole A.X) < (W.V.pullback hf).data.a (whole A.X)
    rw [(W.V.pullback_ranks hf B.smooth _).2, hf.imageClosure_whole hd, he]
    exact ha
  · intro Y
    change (W.V.pullback hf).data.p Y = sdim Y
    rw [W.V.pullback_period hf B.smooth, hp, hf.sdim_imageClosure_of_finite_fibers hfin]

theorem orbit_pullback (V : Variation B.M r) (h : V.OrbitFromMonodromy)
    (hf : A.M.RegularInCharts B.M f) (hd : DenseRange f) :
    (V.pullback hf).OrbitFromMonodromy := by
  let x := Classical.arbitrary A.X
  refine ⟨x, ?_⟩
  rw [(V.pullback_ranks hf B.smooth _).2, hf.imageClosure_whole hd,
    Variation.monodromyOrbitRank, V.pullback_monodromy_lie_of_dense hf hd x]
  exact h.at_point (f x)

/-- The principal congruence condition is uniform over all marks. Levels
three and four give neat monodromy, including after taking powers. -/
theorem exists_principal (V : Variation B.M r) (l : ℕ) [NeZero l] :
    ∃ (A : ModelObj) (f : A.X → B.X) (hf : A.M.RegularInCharts B.M f),
      DenseRange f ∧ (∀ y, (f ⁻¹' {y}).Finite) ∧
      (∀ y : A.X, ∀ e ∈ (V.pullback hf).monodromyGroup y, e.Principal l) ∧
      sdim (whole A.X) = sdim (whole B.X) := by
  obtain ⟨P, A, f, hf, _, _, hfin, hd', hdim, hlevel⟩ := V.exists_finite_open_connectedLevel (B := B) l
  let g := P.regular.comp hf
  have hg (y : B.X) : ((P.val ∘ f) ⁻¹' {y}).Finite := by
    by_cases hy : y ∈ range P.val
    · obtain ⟨v, rfl⟩ := hy
      exact (hfin v).subset (fun _ hu => P.embedding.injective hu)
    exact finite_empty.subset (fun a ha => (hy ⟨f a, ha⟩).elim)
  exact ⟨A, _, g, hd', hg, fun y e he =>
    (((V.pullback g).mem_connectedPrincipalGroup A.smooth y l e).mp (hlevel y he)).2.2, hdim⟩

theorem exists_pullback_level {w : ℤ} (C W : WeightedVariation B.M w)
    (h : W.V.OrbitFromMonodromy) (hc : C.V.data.p (whole B.X) = 0)
    (hd : Dense (optimalPoints (C.plus W).V (whole B.X))) (l : ℕ) [NeZero l] :
    ∃ (A : ModelObj) (f : A.X → B.X) (hf : A.M.RegularInCharts B.M f),
      DenseRange f ∧ (∀ y, (f ⁻¹' {y}).Finite) ∧
      (pullback hf W).V.OrbitFromMonodromy ∧ (pullback hf C).V.data.p (whole A.X) = 0 ∧
      Dense (optimalPoints ((pullback hf C).plus (pullback hf W)).V (whole A.X)) ∧
      (∀ y : A.X, ∀ e ∈ (pullback hf W).V.monodromyGroup y, e.Principal l) ∧
      sdim (whole A.X) = sdim (whole B.X) ∧
      (pullback hf C).V.data.a (whole A.X) = C.V.data.a (whole B.X) := by
  obtain ⟨A, _, g, hd', hg, hlevel, hdim⟩ := exists_principal W.V l
  refine ⟨A, _, g, hd', hg, orbit_pullback W.V h g hd', ?_, ?_, hlevel, hdim, ?_⟩
  · change (C.V.pullback g).data.p (whole A.X) = 0
    rw [C.V.pullback_period g B.smooth, g.imageClosure_whole hd', hc]
  · exact dense_optimal_pullback (C.plus W).V g hd' hg hd
  change (C.V.pullback g).data.a (whole A.X) = _
  rw [(C.V.pullback_ranks g B.smooth _).2, g.imageClosure_whole hd']

theorem exists_level (C W : WeightedVariation B.M 0) {z : B.X}
    (h : ArithmeticSamples.Moving W z) (hc : C.V.data.p (whole B.X) = 0)
    (hd : Dense (optimalPoints (C.plus W).V (whole B.X))) (l : ℕ) [NeZero l] :
    ∃ (A : ModelObj) (T U : WeightedVariation A.M 0) (x : A.X),
      ArithmeticSamples.Moving U x ∧ T.V.data.p (whole A.X) = 0 ∧
      Dense (optimalPoints (T.plus U).V (whole A.X)) ∧
      (∀ y : A.X, ∀ e ∈ U.V.monodromyGroup y, e.Principal l) ∧
      sdim (whole A.X) = sdim (whole B.X) ∧
      T.V.data.a (whole A.X) = C.V.data.a (whole B.X) ∧ U.r = W.r := by
  obtain ⟨A, f, hf, hd', hfin, _, hc', hdense, hlevel, hdim, ha⟩ :=
    exists_pullback_level C W h.1.orbitFromMonodromy hc hd l
  let x := Classical.arbitrary A.X
  exact ⟨A, pullback hf C, pullback hf W, x, moving_pullback W h hf hd' hfin x,
    hc', hdense, hlevel, hdim, ha, rfl⟩

end
end ZilberPink.Coordinates.NeatPower

/-!
## Moving systems on ordinary powers

A positive-dimensional member of a power cannot be contracted if
every contracted member of the original base has dimension zero.
The lower bound on the dimension of a contracted extension then
gives full period dimension for each member of the power.
-/

namespace ZilberPink.Coordinates.JointMoving
open Set ModelObj WeightedVariation
open private Variation.empty_orbit from ZilberPink.Geometric.Factors
noncomputable section
variable {w : ℤ}

private theorem dimension_le_cover (B : ModelObj) (k : ℕ)
    (Z : Subvariety (origin.power B k).X) (T : Fin k → Subvariety B.X)
    (h : ∀ i, ∀ x ∈ (Z : Set (origin.power B k).X), origin.slot B k i x ∈ (T i : Set B.X)) :
    sdim Z ≤ ∑ i, sdim (T i) := by
  induction k with
  | zero =>
    rw [Fin.sum_univ_zero, ← origin_dimension]
    exact (sdim_strictMono origin.smooth.1).monotone (le_whole Z)
  | succ k ih =>
    let D := origin.power B k
    let X := (D.M.regular_fst B.M).imageClosure Z
    have hX : sdim X ≤ ∑ i : Fin k, sdim (T i.succ) := by
      refine ih X (fun i => T i.succ) fun i => closure_minimal ?_
        ((T i.succ).isClosed.preimage (origin.slot_regular B k i).continuous)
      rintro _ ⟨z, hz, rfl⟩
      exact h i.succ z hz
    have hl : Z ≤ D.M.productVariety B.M X (T 0) :=
      fun z hz => ⟨subset_closure ⟨z, hz, rfl⟩, h 0 z hz⟩
    refine ((sdim_strictMono (D.product B).smooth.1).monotone hl).trans ?_
    refine (D.M.sdim_productVariety B.M X (T 0)).le.trans ?_
    rw [Fin.sum_univ_succ]
    omega

theorem sum_dimension (B : ModelObj) (k : ℕ) (Y : Subvariety (origin.power B k).X) :
    sdim Y ≤ ∑ i, sdim ((origin.slot_regular B k i).imageClosure Y) :=
  dimension_le_cover B k Y _ fun _ x hx => subset_closure ⟨x, hx, rfl⟩

theorem ambient (D B : ModelObj) (W : WeightedVariation B.M w) (h : W.V.OrbitFromMonodromy) (k : ℕ) :
    (D.joint B W k).V.data.a (whole (D.power B k).X) = (k : ℤ) * W.V.data.a (whole B.X) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact Variation.empty_orbit w (whole D.X)
  | succ k ih =>
    rw [D.joint_succ]
    let A := D.power B k
    let J := D.joint B W k
    have he := J.V.productSum_domain_left W.V (W.weight.trans J.weight.symm) h (whole A.X)
    rw [A.M.productVariety_whole] at he
    refine he.trans ?_
    rw [show J.V.data.a (whole A.X) = _ from ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

variable {B : ModelObj}

theorem full_period (W : WeightedVariation B.M w) (h : ∀ Y, W.V.data.p Y = sdim Y)
    (k : ℕ) (Y : Subvariety (origin.power B k).X) : (origin.joint B W k).V.data.p Y = sdim Y := by
  let A := origin.power B k
  let J := origin.joint B W k
  obtain ⟨x, hx⟩ := Y.isIrreducible.1
  obtain ⟨Z, _, _, hz, hd⟩ := J.V.exists_large_flat_extension
    (show point x ≤ Y from singleton_subset_iff.mpr hx) (J.V.period_point x)
  have hu (i : Fin k) : sdim ((origin.slot_regular B k i).imageClosure Z) ≤ 0 := by
    let f := origin.slot_regular B k i
    have hs : pullback f W ∈ origin.slotList B W k := List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have hr : J.V.LocalHodgeRepresentation (W.V.pullback f) := (quotient_of_mem hs).representation
    have hp := hr.period_le A.smooth Z
    rw [hz, W.V.pullback_period _ B.smooth, h] at hp
    exact hp
  have hb := (sum_dimension B k Z).trans (Finset.sum_nonpos fun i _ => hu i)
  exact le_antisymm (J.V.period_le_sdim Y) (sub_nonpos.mp (hd.trans hb))

theorem power (W : WeightedVariation B.M 0) {u : B.X} (h : ArithmeticSamples.Moving W u)
    {k : ℕ} (hk : 0 < k) (x : (origin.power B k).X) : ArithmeticSamples.Moving (origin.joint B W k) x := by
  obtain ⟨hf, hr, hi, hs, hd, ha, hp⟩ := h
  obtain ⟨y, hy⟩ := origin.joint_noMonodromyInvariants B W hi k
  have hn : (0:ℤ) < k := Int.natCast_pos.mpr hk
  refine ⟨origin.joint_fullMonodromyLie B W hf k x, origin.joint_monodromyDimension_eq_rank B W hr k,
    hy.at_point x, ?_, ?_, ?_, full_period W hp k⟩
  · rw [PointExcess.power_rank]
    exact hs.trans (Nat.le_mul_of_pos_left _ hk)
  · rw [origin.dim_power, origin_dimension, zero_add]
    exact mul_pos hn hd
  rw [origin.dim_power, origin_dimension, zero_add, ambient _ _ _ hf.orbitFromMonodromy]
  exact mul_lt_mul_of_pos_left ha hn

/-! ## A common congruence level on all slots -/

open HodgeSum

private theorem principal_block {r s l : ℕ} {e : RationalChange r} {f : RationalChange s}
    {g : RationalChange (r+s)} (he : e.Principal l) (hf : f.Principal l)
    (hg : g.l = block e.l f.l) : g.Principal l := by
  obtain ⟨A, hA, hA'⟩ := he
  obtain ⟨T, hT, hT'⟩ := hf
  refine ⟨block A T, ?_, ?_⟩
  · rw [hg, ←hA, ←hT]
    exact block_map A T (Int.castRingHom ℂ)
  change (block A T).map (Int.castRingHom (ZMod l)) = 1
  rw [block_map, show A.map (Int.castRingHom (ZMod l)) = 1 from hA',
    show T.map (Int.castRingHom (ZMod l)) = 1 from hT', block_one]

theorem principal (D B : ModelObj) (W : WeightedVariation B.M w) {l : ℕ}
    (h : ∀ x, ∀ e ∈ W.V.monodromyGroup x, e.Principal l) (k : ℕ) (x : (D.power B k).X) :
    ∀ e ∈ (D.joint B W k).V.monodromyGroup x, e.Principal l := by
  induction k with
  | zero =>
    change ∀ e ∈ (emptyVariation D.M w).monodromyGroup x, e.Principal l
    exact fun _ _ => ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | succ k ih =>
    let A := D.power B k
    let J := D.joint B W k
    rw [D.joint_succ]
    change ∀ e ∈ (J.V.productSum W.V (W.weight.trans J.weight.symm)).monodromyGroup x, e.Principal l
    rintro _ ⟨γ, rfl⟩
    exact principal_block (h x.snd _ ⟨(A.M.regular_snd B.M).onPath γ, rfl⟩)
      (ih x.fst _ ⟨(A.M.regular_fst B.M).onPath γ, rfl⟩)
      (J.V.productSum_transport W.V (W.weight.trans J.weight.symm) γ)

end
end ZilberPink.Coordinates.JointMoving

/-!
## Returning optimal points to the original base

For a dominant regular map of smooth bases, any competitor through
the image admits a member of its inverse image through the given
point with at least the same dimension. The Hodge orbit dimension
of that member is bounded above by the competitor's.
-/

namespace ZilberPink.Coordinates.JointMoving
open Set RankSections ModelObj WeightedVariation
noncomputable section

variable {A B : ModelObj} {f : A.X → B.X} {r : ℕ} (V : Variation B.M r)
    (hf : A.M.RegularInCharts B.M f) (hd : DenseRange f)

include hd in
theorem maps_optimal : MapsTo f (optimalPoints (V.pullback hf) (whole A.X))
    (optimalPoints V (whole B.X)) := by
  intro x hx
  refine ⟨le_whole _, fun Z _ hz => ?_⟩
  letI := A.M.noetherian
  let Y := whole A.X
  have he : hf.imageClosure Y = whole B.X := hf.imageClosure_whole hd
  obtain ⟨T, hT, hxT⟩ := exists_maximal_inside (Y.isClosed.inter (Z.isClosed.preimage hf.continuous))
    (show point x ∈ inside _ from singleton_subset_iff.mpr ⟨mem_univ x, hz.le rfl⟩)
  have hi := hf.inverse_dim_of_regular (show Z ≤ hf.imageClosure Y from he.symm ▸ le_whole Z)
    hT (D := ∅) isClosed_empty (fun h => h (hxT rfl)) (by
      rw [he]
      exact fun t _ _ => B.smooth.2.immersedPlot t)
  have hh := hf.sdim_imageClosure_le Y
  have hc : sdim Z ≤ sdim T := by omega
  have hp : 0 < sdim Z := by simpa only [B.point_dim] using sdim_strictMono B.smooth.1 hz
  have ht := hx.2 T (le_whole _) (lt_of_le_of_ne hxT
    (ne_of_apply_ne sdim ((A.point_dim x).trans_lt (hp.trans_le hc)).ne))
  have ha : hf.imageClosure T ≤ Z :=
    closure_minimal (image_subset_iff.mpr (fun _ hu => (hT.1 hu).2)) Z.isClosed
  rw [Variation.source_defect_point, Variation.source_defect_sdim, V.pullback_pointOrbitRank,
    (V.pullback_ranks hf B.smooth T).2] at ht
  rw [Variation.source_defect_point, Variation.source_defect_sdim]
  exact ht.trans_le (sub_le_sub (V.domain_mono ha) hc)

include hd in
theorem dense_of_pullback (h : Dense (optimalPoints (V.pullback hf) (whole A.X))) :
    Dense (optimalPoints V (whole B.X)) := by
  have hm := maps_optimal V hf hd
  refine fun x => closure_minimal ?_ isClosed_closure (hd x)
  rintro _ ⟨y, rfl⟩
  exact map_mem_closure hf.continuous (h y) hm

variable {w : ℤ}

theorem dense_power_of_pullback (W : WeightedVariation B.M w) (hf : A.M.RegularInCharts B.M f)
    (hd : DenseRange f) (k : ℕ)
    (h : Dense (optimalPoints (origin.joint A (pullback hf W) k).V (whole (origin.power A k).X))) :
    Dense (optimalPoints (origin.joint B W k).V (whole (origin.power B k).X)) := by
  let D := origin.power A k
  let c := Classical.arbitrary origin.X
  let g := fun _ : D.X => c
  let s := fun i => f ∘ origin.slot A k i
  let F := D.powerMap origin B g s
  let hg := D.M.regular_const origin.M c
  let hs := fun i => hf.comp (origin.slot_regular A k i)
  let hF : D.M.RegularInCharts (origin.power B k).M F := D.regular_powerMap origin B hg hs
  have hD : DenseRange F := by
    refine (origin.dense_slots B hd k).mono ?_
    intro y hy
    choose x hx using (show ∀ i, ∃ x, f x = origin.slot B k i y from hy)
    let z := origin.powerMap origin A id (fun i _ => x i) c
    refine ⟨z, RelativeExcess.slot_ext (B := B) (n := k) fun i => ?_⟩
    rw [show origin.slot B k i (F z) = _ from D.slot_powerMap origin B g s i z]
    change f (origin.slot A k i z) = _
    rw [show origin.slot A k i z = x i from origin.slot_powerMap origin A id _ i c, hx]
  have he : pullback hF (origin.joint B W k) = origin.joint A (pullback hf W) k := by
    rw [show pullback hF _ = _ from D.pullback_joint_powerMap origin B W hg hs, List.ofFn_eq_map]
    rfl
  refine dense_of_pullback (origin.joint B W k).V hF hD ?_
  change Dense (optimalPoints (pullback hF (origin.joint B W k)).V (whole D.X))
  rwa [he]

end
end ZilberPink.Coordinates.JointMoving

/-!
## Passing to weight zero

Taking the endomorphism variation of each summand preserves orbit
dimensions on all subvarieties, including those of every power.
-/

namespace ZilberPink.Coordinates

open Set RankSections ModelObj WeightedVariation SpinSweep
open private ShortPower.preserves_pull from ZilberPink.MatchGeneratedPull
noncomputable section

variable {B : ModelObj} {w u : ℤ} {W : WeightedVariation B.M w} {T : WeightedVariation B.M u}

theorem SpinSweep.Preserves.optimal_eq (h : Preserves (B := B) W T) (Y : Subvariety B.X) :
    optimalPoints W.V Y = optimalPoints T.V Y := by
  have he : W.V.data.e = T.V.data.e := by
    funext Z
    rw [Variation.source_defect_sdim, Variation.source_defect_sdim, h.orbit]
  unfold optimalPoints
  rw [he]

theorem SpinSweep.Preserves.on_power (h : Preserves (B := B) W T) (k : ℕ) :
    Preserves (B := origin.power B k) (origin.joint B W k) (origin.joint B T k) := by
  induction k with
  | zero => exact Preserves.of_both (representation_empty _ _) (representation_empty _ _)
  | succ k ih =>
    let D := origin.power B k
    rw [origin.joint_succ, origin.joint_succ]
    exact (ShortPower.preserves_pull (C := D.product B) (D.M.regular_snd B.M) h).plus
      (ShortPower.preserves_pull (C := D.product B) (D.M.regular_fst B.M) ih)

variable (W)

theorem FrozenPower.adjoint_eq : Preserves (B := B) W (MovingField.adjoint W) :=
  ⟨W.V.representation_endomorphisms, fun Y => (W.V.endomorphisms_orbit Y).symm⟩

theorem FrozenPower.adjoint_moving (h : W.V.OrbitFromMonodromy) :
    (MovingField.adjoint W).V.OrbitFromMonodromy := by
  obtain ⟨z, hz⟩ := h
  have he := congrFun (W.V.weakDefect_endomorphisms (B := B)) (whole B.X)
  unfold HorizontalDimension.weakDefect at he
  rw [Variation.moving_rank_whole (B := B) W.V.endomorphisms z,
    Variation.moving_rank_whole (B := B) W.V z] at he
  refine ⟨z, ?_⟩
  change W.V.endomorphisms.monodromyOrbitRank z = W.V.endomorphisms.data.a (whole B.X)
  rw [W.V.endomorphisms_orbit]
  omega

end
end ZilberPink.Coordinates
