import ZilberPink.ComparisonTensorMoving
import ZilberPink.ComparisonTensorBlocks
import ZilberPink.ComparisonTensorLattice
import ZilberPink.FFCombined

/-!
# Intrinsic bounds on every moving power

After taking the direct sum on a power, its endomorphism
variation still contains all the original adjoint blocks.
-/

namespace ZilberPink.Coordinates

noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel Y m} {w : ℤ}

namespace WeightedVariation

variable {V W : WeightedVariation M w} {U T : WeightedVariation M 0}

private def endSlot (V : WeightedVariation M w) : WeightedVariation M 0 := ⟨V.r*V.r,V.V.endomorphisms,rfl⟩

theorem end_quotient_plus (h : V.V.endomorphisms.LocalHodgeQuotient U.V)
    (g : W.V.endomorphisms.LocalHodgeQuotient T.V) :
    (V.plus W).V.endomorphisms.LocalHodgeQuotient (U.plus T).V :=
  (V.V.end_directSum_subobject W.V (V.weight.trans W.weight.symm)).quotient.trans
    (quotient_plus (U:=endSlot V) (W:=endSlot W) h g)

theorem end_quotient_pullback [IrreducibleSpace Y] (hs : N.Smooth) {f : Y → X} (hf : N.RegularInCharts M f)
    (h : V.V.endomorphisms.LocalHodgeQuotient U.V) :
    (V.pullback hf).V.endomorphisms.LocalHodgeQuotient (U.pullback hf).V := by
  refine Variation.LocalHodgeQuotient.of_pointwise hs ?_ (fun y => ?_)
  · exact h.1
  exact h.pointwise (f y)

theorem end_quotient_empty (M : ProjectiveModel X n) (w : ℤ) :
    (empty M w).V.endomorphisms.LocalHodgeQuotient (empty M 0).V := by
  refine ⟨rfl,fun x => ⟨x,x,MTQuotient.identity 0,?_⟩⟩
  exact ((empty M w).V.openPatch x x ((empty M w).V.covers x)).mono fun y hy =>
    ⟨hy,hy,fun _ _ => Matrix.ext fun i _ => Fin.elim0 i⟩

theorem end_quotient_sum {L : List (WeightedVariation M w)} {K : List (WeightedVariation M 0)}
    (h : List.Forall₂ (fun V U => V.V.endomorphisms.LocalHodgeQuotient U.V) L K) :
    (sum L).V.endomorphisms.LocalHodgeQuotient (sum K).V := by
  induction h with
  | nil => exact end_quotient_empty M w
  | cons h _ ih => exact end_quotient_plus h ih

end WeightedVariation

namespace ModelObj

variable (D B : ModelObj) {V : WeightedVariation B.M w} {W : WeightedVariation B.M 0}

theorem end_quotient_joint (h : V.V.endomorphisms.LocalHodgeQuotient W.V) (k : ℕ) :
    (D.joint B V k).V.endomorphisms.LocalHodgeQuotient (D.joint B W k).V := by
  apply WeightedVariation.end_quotient_sum
  unfold slotList
  generalize List.finRange k = L
  induction L with
  | nil => exact .nil
  | cons j L ih =>
    exact .cons (WeightedVariation.end_quotient_pullback (D.power B k).smooth (D.slot_regular B k j) h) ih

theorem moving_intrinsicEstimate_power {z : B.X} (E : V.V.MonodromySplit B.smooth z) (k : ℕ)
    (hv : (D.joint B V k).V.HasHeightComparison) (A : Set (D.power B k).X) :
    (D.joint B E.moving.weighted k).V.HasIntrinsicEstimate A := by
  have h := D.end_quotient_joint B (V:=V) (W:=E.moving.weighted) (V.V.endSubsystem_subobject B.smooth z E.moving).quotient k
  obtain ⟨d,hd⟩ := h.arithmetic_height (D.power B k).smooth (hv.endomorphisms (D.power B k).smooth)
  exact ((D.joint B E.moving.weighted k).V.hasIntrinsicEstimate_iff_polynomial A).mpr ⟨d,fun Z _ hZ => hd Z hZ⟩

end ModelObj
end
end ZilberPink.Coordinates
