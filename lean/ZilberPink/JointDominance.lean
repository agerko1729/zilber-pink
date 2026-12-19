import ZilberPink.JointDominancePair
import ZilberPink.MultisectionSolvable

/-!
# Arithmetic Hodge realization over products

The individual maps may be dominant even when the combined
image is contained in a proper subvariety of the product.
The exact criterion is finiteness of the original monodromy
on the common kernel. No finite-index hypothesis concerns
the image of the combined map.
-/

namespace ZilberPink.Coordinates

open Set Function ProjectiveModel
noncomputable section

namespace ModelObj

inductive FactorwiseDominant (A : ModelObj) : (B : ModelObj) → (A.X → B.X) → Prop
  | factor {B : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) (hd : DenseRange f) :
      FactorwiseDominant A B f
  | pair {B C : ModelObj} {f : A.X → B.X} {g : A.X → C.X}
      (hf : FactorwiseDominant A B f) (hg : FactorwiseDominant A C g) :
      FactorwiseDominant A (B.product C) (fun x => Product.mk (f x) (g x))

variable {A B : ModelObj} {f : A.X → B.X} (h : A.FactorwiseDominant B f)

include h in
theorem FactorwiseDominant.regular : A.M.RegularInCharts B.M f := by
  induction h with
  | factor hf _ => exact hf
  | pair _ _ ih jh => exact ih.segreMk jh

theorem FactorwiseDominant.hodgeLifts : h.regular.HasHodgeLifts := by
  induction h with
  | factor hf hd => exact hf.hasHodgeLifts_of_denseRange hd
  | pair _ _ ih jh => exact ih.segreMk jh

end ModelObj

variable {A B : ModelObj} {f : A.X → B.X} {hf : A.M.RegularInCharts B.M f}
    {r : ℕ} {V : Variation A.M r} {z : A.X} (D : V.MonodromySplit A.smooth z)

theorem Variation.MonodromySplit.finiteKernel_of_betti
    (h : BettiInclusion (hf.loops z) (D.moving.variation.piMatrices (A.M.point z))) :
    V.FiniteKernelImage hf z :=
  (D.finite_on_normal_iff _).mpr fun g hg => h.kills_kernel g hg

theorem Variation.LoopInclusion.betti {s t : ℕ} {U : Variation B.M s} {W : Variation A.M t}
    (h : (U.pullback hf).LoopInclusion W z) : BettiInclusion (hf.loops z) (W.piMatrices (A.M.point z)) := by
  obtain ⟨X,hi,he⟩ := h
  rw [U.piMatrices_pullback] at he
  exact ⟨s,U.piMatrices (B.M.point (f z)),X,hi,he⟩

namespace ProjectiveModel.RegularInCharts.HasHodgeLifts

variable (h : hf.HasHodgeLifts)

include h in
theorem finiteKernel_iff_betti :
    V.FiniteKernelImage hf z ↔ BettiInclusion (hf.loops z) (D.moving.variation.piMatrices (A.M.point z)) := by
  refine ⟨fun hv => ?_,D.finiteKernel_of_betti⟩
  obtain ⟨_,hi⟩ := h D hv
  exact hi.betti

include h in
theorem finiteKernel_iff_hodge :
    V.FiniteKernelImage hf z ↔ ∃ W : WeightedVariation B.M 0, (W.V.pullback hf).LoopInclusion D.moving.variation z :=
  ⟨h D,fun ⟨_,hi⟩ => D.finiteKernel_of_betti hi.betti⟩

include h in
theorem exists_comparison (hv : V.FiniteKernelImage hf z) :
    ∃ W : WeightedVariation B.M 0, (W.V.pullback hf).LoopInclusion D.moving.variation z ∧
      (W.V.pullback hf).LocalHodgeRepresentation D.moving.variation := by
  obtain ⟨W,hi⟩ := h D hv
  obtain ⟨J,hJ⟩ := hi.loopMap
  exact ⟨W,hi,D.representation_of_loopMap hJ W.weight⟩

include h in
theorem exists_realization (hb : B.M.StableOverAlgebraics) (hv : V.FiniteKernelImage hf z) :
    ∃ R : V.MovingLoopRealization A.smooth, R.C = A ∧ R.B = B := by
  obtain ⟨E⟩ := V.exists_monodromySplit_smooth A.smooth z
  obtain ⟨W,hW⟩ := h E hv
  obtain ⟨R,he,hR,_⟩ := E.realization_of_inclusion hf hb W hW (fun _ _ => True) trivial
  exact ⟨R,he,hR⟩

include h in
theorem finiteOptima (hb : B.M.StableOverAlgebraics) (hv : V.FiniteKernelImage hf z)
    (hp : ∀ W : WeightedVariation B.M 0, B.ArithmeticJointFinite W) : V.FiniteOptima := by
  obtain ⟨E⟩ := V.exists_monodromySplit_smooth A.smooth z
  obtain ⟨W,_,hW⟩ := h.exists_comparison E hv
  exact E.finiteOptima_iff.mp (A.finiteOptima_plus_of_representation_joint B W E.moving.weighted
    E.fixed.weighted hf hb hW E.zero (hp W))

end ProjectiveModel.RegularInCharts.HasHodgeLifts
end
end ZilberPink.Coordinates
