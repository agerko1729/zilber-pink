import ZilberPink.ExtensionGeometrySplitting

/-!
# Compatibility on the extended overlaps

Inclusion of a Hodge summand can be tested by an
identity of projections. The projections are continuous
and the transition is constant near each point.
-/

namespace ZilberPink.Coordinates.Variation.PunctureMark

open PuncturedLine HorizontalExtension FixedPart Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {U : Set X} [Nonempty U] {ho : IsOpen U} {V : Variation (M.restrictOpen ho) r}
    (P L : V.PunctureMark) (hs : M.Smooth) {x : X}

theorem maps_piece (hp : x ∈ P.W) (hl : x ∈ L.W) (p : ℤ) :
    MapsTo (P.overlap L hs x).l.mulVec (piece V.label (L.splitting hs x) p) (piece V.label (P.splitting hs x) p) := by
  intro v hv
  let e := P.overlap L hs x
  let T := fun (A : V.PunctureMark) (y : M.Points) => parts V.label (A.splitting hs (M.value y)) p
  let F := fun y => e.l.mulVec ((T L y).mulVec v)
  have hc (A : V.PunctureMark) (hA : x ∈ A.W) : ContinuousAt (T A) (M.point x) :=
    continuousAt_pi.mp (continuous_parts hs ((A.near hA).mono fun _ h => A.hodge hs h)) p
  have hF : ContinuousAt F (M.point x) :=
    continuousAt_mulVec continuousAt_const (continuousAt_mulVec (hc L hl) continuousAt_const)
  have he : ∀ᶠ y in 𝓝[M.value ⁻¹' U] (M.point x), (T P y).mulVec (F y) = F y := by
    apply eventually_nhdsWithin_iff.mpr
    apply (M.eventually_point_iff x _).mpr
    apply (((P.near hp).and (L.near hl)).and (P.locallyConstant L hs hp hl)).mono
    intro y hy hu
    let u : U := ⟨y,hu⟩
    apply (piece_iff_parts (P.hodge hs hy.1.1).1.basis p _).mp
    change e.l.mulVec ((parts V.label (L.splitting hs u.val) p).mulVec v) ∈ piece V.label (P.splitting hs u.val) p
    rw [P.splitting_val,L.splitting_val,← P.overlap_piece L hs u hy.1.1 hy.1.2 p,hy.2]
    exact mem_image_of_mem _ (parts_apply V.label (L.H u) p v ▸ hodgeComponent_mem ..)
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (dense_points M ho (nonempty_coe_sort.mp inferInstance) (M.point x))
  have ht := tendsto_nhds_unique ((continuousAt_mulVec (hc P hp) hF).continuousWithinAt.tendsto.congr' he)
    hF.continuousWithinAt.tendsto
  have he' : F (M.point x) = e.l.mulVec v := congrArg e.l.mulVec ((piece_iff_parts (L.hodge hs hl).1.basis p v).mp hv)
  rw [he'] at ht
  exact (piece_iff_parts (P.hodge hs hp).1.basis p _).mpr ht

theorem compatibility (hp : x ∈ P.W) (hl : x ∈ L.W) (p : ℤ) :
    (P.overlap L hs x).l.mulVec '' piece V.label (L.splitting hs x) p = piece V.label (P.splitting hs x) p := by
  refine (P.maps_piece L hs hp hl p).image_subset.antisymm ?_
  intro v hv
  refine ⟨_,L.maps_piece P hs hl hp p hv,?_⟩
  rw [← P.overlap_inv L hs hp hl,RationalChange.inv_l,Matrix.mulVec_mulVec,RationalChange.lv,Matrix.one_mulVec]

end ZilberPink.Coordinates.Variation.PunctureMark
