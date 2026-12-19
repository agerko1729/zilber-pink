import ZilberPink.FFAxes
import ZilberPink.FFBlockQuotient
import ZilberPink.SPRegular

/-!
# Joint variations with frozen fibers

A fiber is frozen by pulling back along the constant map to
that point. Retaining fewer summands enlarges the subspace of
a given right Lie algebra which acts independently of them.
-/

namespace ZilberPink.Coordinates.WeightedVariation

open HodgeSum

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {w : ℤ}
    (V C : WeightedVariation M w)

noncomputable def freeze (x : X) : WeightedVariation M w := pullback (M.regular_const M x) V

noncomputable def frozenList (L : List X) : WeightedVariation M w := sum (L.map V.freeze)

/-- One moving slot followed by the fixed slots. -/
noncomputable def withFrozen (L : List X) : WeightedVariation M w := V.plus (V.frozenList L)

theorem frozenList_cons (x : X) (L : List X) :
    V.frozenList (x :: L) = (V.freeze x).plus (V.frozenList L) := rfl

theorem frozenList_frames (L : List X) (x y : X) :
    (V.frozenList L).V.H x x = (V.frozenList L).V.H y y := by
  induction L with
  | nil => rfl
  | cons u L ih => exact congrArg (block (V.V.H u u)) ih

/-- The right coordinate of the kernel of the left projection. -/
noncomputable def axis (x : X) : Submodule ℂ (Mat C.r) :=
  V.V.rightAxis C.V (V.weight.trans C.weight.symm) x

theorem mem_axis (x : X) (T : Mat C.r) :
    T ∈ V.axis C x ↔ block 0 T ∈ (V.plus C).V.pointLieSpace x :=
  V.V.mem_rightAxis C.V _ x T

theorem axis_le (x : X) : V.axis C x ≤ C.V.pointLieSpace x :=
  V.V.rightAxis_le C.V _ x

theorem axis_withFrozen (L : List X) (x : X) :
    (V.withFrozen L).axis C x = (V.frozenList (x :: L)).axis C x := rfl

theorem frozenList_axis_eq (L : List X) (x y : X) (hc : C.V.H x x = C.V.H y y) :
    (V.frozenList L).axis C x = (V.frozenList L).axis C y := by
  let U := V.frozenList L
  have he : (U.plus C).V.H x x = (U.plus C).V.H y y :=
    congrArg₂ block (V.frozenList_frames L x y) hc
  ext T
  rw [mem_axis, mem_axis]
  change block 0 T ∈ lie (pointGroup (U.plus C).V.weight (U.plus C).V.label ((U.plus C).V.H x x)) ↔ _
  rw [he]
  rfl

variable {V} {U : WeightedVariation M w}

theorem axis_anti (h : V.V.LocalHodgeQuotient U.V) (x : X) : V.axis C x ≤ U.axis C x := by
  obtain ⟨P, hp⟩ := h.preferred x
  have hi : C.V.ChartQuotient C.V x x (MTQuotient.identity C.r) x :=
    ⟨C.V.covers x, C.V.covers x, MTQuotient.identity_compatible _ _ _⟩
  have hq := chartQuotient_plus hp.self hi
  obtain ⟨_, _, he, _⟩ := hq.projection ((V.plus C).weight.trans (U.plus C).weight.symm)
  change ((V.plus C).V.pointLieSpace x).map _ = (U.plus C).V.pointLieSpace x at he
  intro T ht
  rw [mem_axis, ← he]
  refine ⟨block 0 T, (V.mem_axis C x T).mp ht, ?_⟩
  change (P.plus (MTQuotient.identity C.r)).l (block 0 T) = block 0 T
  rw [MTQuotient.l_plus_block, map_zero, MTQuotient.l_identity]

theorem quotient_freeze (h : V.V.LocalHodgeQuotient U.V) (x : X) :
    (V.freeze x).V.LocalHodgeQuotient (U.freeze x).V := by
  obtain ⟨P, hp⟩ := h.preferred x
  refine ⟨h.1, fun y => ⟨y, y, P, M.near_of_forall y ?_⟩⟩
  exact fun _ => hp.self

theorem quotient_frozenList (h : V.V.LocalHodgeQuotient U.V) (L : List X) :
    (V.frozenList L).V.LocalHodgeQuotient (U.frozenList L).V := by
  induction L with
  | nil => exact Variation.LocalHodgeQuotient.refl _
  | cons x L ih => exact quotient_plus (quotient_freeze h x) ih

theorem quotient_withFrozen (h : V.V.LocalHodgeQuotient U.V) (L : List X) :
    (V.withFrozen L).V.LocalHodgeQuotient (U.withFrozen L).V :=
  quotient_plus h (quotient_frozenList h L)

end ZilberPink.Coordinates.WeightedVariation
