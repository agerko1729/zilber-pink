import ZilberPink.RationalSweepBound
import ZilberPink.PairDropFiniteness

/-! Arithmetic point tests transfer along equivariant regular maps. -/

namespace ZilberPink.Coordinates

open Set ModelObj WeightedVariation
noncomputable section
variable {A B : ModelObj} {w : ℤ} {r : ℕ} {V : Variation B.M r} {Y : Subvariety A.X}

theorem Variation.BoundsArithmeticPoints.pullback
    {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    (ha : A.M.StableOverAlgebraics) (hb : B.M.StableOverAlgebraics)
    (he : ∀ σ x, f (ha.act σ x) = hb.act σ (f x))
    (h : V.BoundsArithmeticPoints (hf.imageClosure Y)) : (V.pullback hf).BoundsArithmeticPoints Y := by
  obtain ⟨D,hD,hd,hsub⟩ := h
  refine ⟨f ⁻¹' D,hD.preimage hf.continuous,fun ht => hd (closure_minimal (image_subset_iff.mpr ht) hD),?_⟩
  intro x hx hX ht
  have hA : Chow.DefinedOverAlgebraics B.M.chow {f x} := by
    apply (hb.definedOverAlgebraics_iff_invariant isClosed_singleton).mpr
    intro σ
    rw [image_singleton,←he]
    have hh := ha.image_eq_of_definedOverAlgebraics hX σ
    rw [image_singleton] at hh
    rw [singleton_injective hh]
  apply hsub (f x) (subset_closure ⟨x,hx,rfl⟩) hA
  change V.pointOrbitRank (f x) < (V.pullback hf).data.e Y at ht
  rw [Variation.source_defect_sdim,(V.pullback_ranks hf B.smooth Y).2] at ht
  exact ht.trans_le (sub_le_sub_left (hf.sdim_imageClosure_le Y) _)

theorem Variation.BoundsArithmeticPoints.representation {r' : ℕ} {U : Variation B.M r'} {Z : Subvariety B.X}
    (h : V.BoundsArithmeticPoints Z) (hu : V.LocalHodgeRepresentation U) : U.BoundsArithmeticPoints Z :=
  (RationalSweep.zero_iff U Z).mp (((RationalSweep.zero_iff V Z).mpr h).representation hu)

namespace RankOneProducts

def PointPowers (W : WeightedVariation B.M w) : Prop :=
  ∀ (n : ℕ) (Y : Subvariety (origin.power B n).X),
    Chow.DefinedOverAlgebraics (origin.power B n).M.chow (Y : Set _) → (origin.joint B W n).V.BoundsArithmeticPoints Y

theorem pointPowers_of_joint (hb : B.M.StableOverAlgebraics) {W : WeightedVariation B.M w} (h : B.ArithmeticJointFinite W) :
    PointPowers W :=
  fun n Y _ => (Variation.boundsDrops_of_finite (h.joint hb origin_stable n _ Y.isClosed)).arithmeticPoints

theorem finite_of_joint (hb : B.M.StableOverAlgebraics) {W : WeightedVariation B.M w} (h : B.ArithmeticJointFinite W) :
    W.V.FiniteOptima := (ArithmeticPullbacks.id hb W).finiteOptima hb h

end RankOneProducts
end
end ZilberPink.Coordinates
