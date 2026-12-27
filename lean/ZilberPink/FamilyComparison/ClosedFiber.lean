import ZilberPink.FamilyComparison.HodgeInjection
import ZilberPink.FamilyComparison.ArithmeticMatches
import ZilberPink.RelativeLineSpread
import ZilberPink.JointDominanceCombine
import ZilberPink.SpreadRetraction

/-!
# Realizing the moving system on a closed fiber

A linear comparison of loop matrices on a dominant source yields a
rational Hodge injection of the moving system into an endomorphism
variation. Spreading the regular map to the stable target realizes
this inclusion on an actual closed fiber of a stable total space.
The ambient polarization yields a flat rational retraction
on the fiber by `RationalHodgeInjection.exists_retraction`.
-/

namespace ZilberPink.Coordinates
open Set Function Topology EndHodge Matrix
noncomputable section

variable {A B C : ModelObj} {r s : ℕ} {V : Variation A.M r} {x : A.X}

namespace Variation
namespace MonodromySplit

variable (E : V.MonodromySplit A.smooth x) {f : C.X → A.X} (hf : C.M.RegularInCharts A.M f)
    (hd : DenseRange f) {z : C.X}

private theorem bracket_mem_at (u : A.X) (v : Vec E.s) :
    unpack (E.E.bracketMatrix.mulVec v) ∈ lieSpace (E.moving.variation.rational_algebraicMonodromy u) := by
  let U := E.moving.variation
  letI := A.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (A.M.point x) (A.M.point u)
  let e := U.transportChange γ
  let I := E.E.bracketMatrix
  have hx : unpack (I.mulVec (e.v.mulVec v)) ∈ lieSpace (U.rational_algebraicMonodromy x) := by
    change I.mulVec _ ∈ E.moving.variation.monodromySpace x
    rw [← E.bracketMatrix_range]
    exact ⟨_, rfl⟩
  have he : I * e.l = action e.l * I := E.bracketMatrix_transport γ
  have hh : I.mulVec v = (action e.l).mulVec (I.mulVec (e.v.mulVec v)) := by
    rw [mulVec_mulVec, ← he, mulVec_mulVec, Matrix.mul_assoc, e.lv, Matrix.mul_one]
  change unpack (I.mulVec v) ∈ _
  rw [hh, action, unpack_mulVec, Matrix.inv_eq_right_inv e.lv]
  exact e.maps_lie (U.transport_maps_algebraicMonodromy γ) hx

private theorem bracket_pullback_torus {u : C.X} (δ : Path (C.M.point u) (C.M.point z))
    (t : ℂ) (ht : t ≠ 0) :
    let T := torusOperator 0 (E.moving.variation.pullback hf).label
      ((E.moving.variation.pullback hf).transportedFrame δ).val t
    E.E.bracketMatrix * T = action T * E.E.bracketMatrix := by
  let U := E.moving.variation.pullback hf
  let B := torusOperator 0 E.moving.label (E.moving.H (f u) (f u)) t
  let e := U.transportChange δ
  have he : torusOperator 0 U.label (U.transportedFrame δ).val t = e.l * B * e.v :=
    U.transported_torus_eq δ t
  have hi {a b : C.X} (γ : Path (C.M.point a) (C.M.point b)) :
      E.E.bracketMatrix * (U.transportChange γ).l = action (U.transportChange γ).l * E.E.bracketMatrix := by
    rw [show U.transportChange γ = _ from E.moving.variation.pullback_transportChange hf γ]
    exact E.bracketMatrix_transport (hf.onPath γ)
  have hl : E.E.bracketMatrix * e.l = action e.l * E.E.bracketMatrix := hi δ
  have hv : E.E.bracketMatrix * e.v = action e.v * E.E.bracketMatrix := by
    simpa only [transportChange_symm_l] using hi δ.symm
  have hb : E.E.bracketMatrix * B = action B * E.E.bracketMatrix :=
    E.bracketMatrix_torus (E.moving.variation.covers (f u)) ht
  dsimp only
  rw [he, action_mul, action_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hl, Matrix.mul_assoc (action e.l), hb]
  simp only [Matrix.mul_assoc, hv]

include hd in
theorem injection_of_loopMap {W : Variation C.M s} (hw : W.weight = 0)
    {F : Mat s →ₗ[ℂ] Mat E.s} (h : W.LoopMap (E.moving.variation.pullback hf) z F) :
    Nonempty ((E.moving.variation.pullback hf).RationalHodgeInjection (A := C) W.endomorphisms z) := by
  refine h.injection_of_bracket hw rfl E.E.bracketMatrix E.bracketMatrix_injective
    E.E.rational_bracketMatrix (fun v => ?_) (fun γ => ?_) (fun {u} δ t ht => ?_)
  · apply (E.moving.variation.pullback hf).lie_le_loopSpan z
    rw [E.moving.variation.pullback_monodromy_lie_of_dense hf hd z]
    exact E.bracket_mem_at (f z) v
  · rw [E.moving.variation.pullback_transportChange hf γ]
    exact E.bracketMatrix_transport (hf.onPath γ)
  · exact E.bracket_pullback_torus hf δ t ht

include hd in
theorem exists_closed_of_loopMap {j : C.X → B.X} (hj : C.M.RegularInCharts B.M j)
    (hb : B.M.StableOverAlgebraics) (W : WeightedVariation B.M 0)
    {F : Mat W.r →ₗ[ℂ] Mat E.s}
    (h : (W.V.pullback hj).LoopMap (E.moving.variation.pullback hf) z F) :
    ∃ (D : PointedSpread C z) (U : WeightedVariation D.S.M 0),
      D.fiberLoops.range = D.baseLoops.ker ∧ U.r = W.r * W.r ∧
      Nonempty ((E.moving.variation.pullback hf).RationalHodgeInjection (A := C) (U.V.pullback D.regular_i) z) := by
  obtain ⟨D, g, hD, hg, he, _⟩ := C.exists_equivariant_spread_map B hj hb z
  let U : WeightedVariation D.S.M 0 := ⟨_, (W.V.pullback hg).endomorphisms, rfl⟩
  refine ⟨D, U, hD, rfl, ?_⟩
  change Nonempty ((E.moving.variation.pullback hf).RationalHodgeInjection (A := C)
    ((W.V.pullback hg).pullback D.regular_i).endomorphisms z)
  rw [W.V.pullback_comp_eq hg D.regular_i hj he]
  exact E.injection_of_loopMap hf hd W.weight h

end MonodromySplit

/-- For a realization on the whole base no additional open
restriction or change of covering is needed. -/
theorem MovingLoopRealization.exists_closed_realization (R : V.MovingLoopRealization A.smooth) :
    ∃ (D : PointedSpread R.C R.z) (U : WeightedVariation D.S.M 0),
      D.fiberLoops.range = D.baseLoops.ker ∧ U.r = R.W.r * R.W.r ∧
      Nonempty ((R.D.moving.variation.pullback R.map).RationalHodgeInjection
        (A := R.C) (U.V.pullback D.regular_i) R.z) :=
  R.D.exists_closed_of_loopMap R.map R.onto.denseRange R.regular R.stable R.W R.loops

/-- A finite classical covering of a dense smooth open appears
as a closed fiber of a stable family. The specified moving system
on the original base injects into the restriction of the variation
on the total space. -/
structure MonodromySplit.ClosedFiberRealization (E : V.MonodromySplit A.smooth x) where
  P : SmoothPiece A (whole A.X)
  C : ModelObj
  f : C.X → P.B.X
  map : C.M.RegularInCharts P.B.M f
  covering : IsCoveringMap map.onPoints
  onto : Surjective f
  fibers : ∀ x, (f ⁻¹' {x}).Finite
  z : C.X
  D : PointedSpread C z
  exact_loops : D.fiberLoops.range = D.baseLoops.ker
  U : WeightedVariation D.S.M 0
  injection : (E.moving.variation.pullback (P.regular.comp map)).RationalHodgeInjection
    (A := C) (U.V.pullback D.regular_i) z

theorem MonodromySplit.genericRealization_iff_closed_fiber (E : V.MonodromySplit A.smooth x) :
    V.GenericMovingRealization (A := A) ↔ Nonempty (E.ClosedFiberRealization (A := A)) := by
  constructor
  · rintro ⟨P, ⟨R⟩⟩
    let u := R.f R.z
    obtain ⟨F⟩ := V.exists_monodromySplit_smooth A.smooth (P.val u)
    have hd : DenseRange P.val := dense_iff_closure_eq.mpr P.closure_range
    have he : (V.pullback P.regular).monodromySpace u = V.monodromySpace (P.val u) :=
      congrArg subspace (V.pullback_monodromy_lie_of_dense P.regular hd u)
    have hi := (F.loopInclusion_pullback R.D he).trans ((E.loopInclusion_change (A := A) F).pullback P.regular u)
    obtain ⟨K, hK⟩ := (hi.pullback R.map R.z).loopMap
    have hden : DenseRange (P.val ∘ R.f) := by simpa only [DenseRange, range_comp, R.onto.range_eq, image_univ] using hd
    obtain ⟨D, U, hD, _, ⟨hU⟩⟩ := E.exists_closed_of_loopMap (P.regular.comp R.map) hden
      R.regular R.stable R.W (R.loops.trans hK)
    exact ⟨⟨P, R.C, R.f, R.map, R.covering, R.onto, R.fibers, R.z, D, hD, U, hU⟩⟩
  rintro ⟨R⟩
  have hd : DenseRange (R.P.val ∘ R.f) := by
    rw [DenseRange, range_comp, R.onto.range_eq, image_univ, dense_iff_closure_eq]
    exact R.P.closure_range
  exact V.genericRealization_of_dominant_inclusion (R.P.regular.comp R.map) R.D.regular_i hd
    R.D.stableS R.U E R.injection.loopInclusion

end Variation

theorem oneArithmeticMatch_iff_closed_fiber :
    OneArithmeticMatch ↔ ∀ (B : ModelObj) (t : ℕ) (W : Variation B.M t)
      (z : B.X) (E : W.MonodromySplit B.smooth z), Nonempty (E.ClosedFiberRealization (A := B)) := by
  rw [oneArithmeticMatch_iff_generic_realization]
  constructor
  · exact fun h B t W _ E => E.genericRealization_iff_closed_fiber.mp (h B t W)
  intro h B t W
  obtain ⟨E⟩ := W.exists_monodromySplit_smooth B.smooth (Classical.arbitrary B.X)
  exact E.genericRealization_iff_closed_fiber.mpr (h B t W _ E)

end
end ZilberPink.Coordinates
