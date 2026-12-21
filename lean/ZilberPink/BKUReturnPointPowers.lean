import ZilberPink.BKUReturnSweepStep
import ZilberPink.BKUReturnPointTransfer
import ZilberPink.BKUReturnFinite

/-!
# Point tests on the powers of a single system

An equivariant map from the Legendre line supplying its
endomorphism variation is enough to run the dimension induction
using only representations of powers of the given system.
-/

namespace ZilberPink.Coordinates.RankOneProducts

open Set ModelObj WeightedVariation Legendre.Factors MovingField
noncomputable section
variable {B : ModelObj} (hb : B.M.StableOverAlgebraics) {w : ℤ} (W : WeightedVariation B.M w)

def HasLegendre : Prop :=
  ∃ (f : line.X → B.X) (hf : line.M.RegularInCharts B.M f),
    (∀ σ x, f (stable_line.act σ x) = hb.act σ (f x)) ∧
    (W.V.pullback hf).LocalHodgeRepresentation ellipticEnd.V

def FromPowers {A : ModelObj} (ha : A.M.StableOverAlgebraics) (U : WeightedVariation A.M 0) : Prop :=
  ∃ (n : ℕ) (f : A.X → (origin.power B n).X) (hf : A.M.RegularInCharts (origin.power B n).M f),
    (∀ σ x, f (ha.act σ x) = (origin.power_stable B origin_stable hb n).act σ (f x)) ∧
    ((origin.joint B W n).V.pullback hf).LocalHodgeRepresentation U.V

variable {hb W}

def HasLegendre.family (h : HasLegendre hb W) : SweepFamily where
  accepts := FromPowers hb W
  pull ha hd _ hf he U hU := by
    obtain ⟨n,g,hg,he',hu⟩ := hU
    exact ⟨n,g ∘ _,hg.comp hf,fun σ x => (congrArg g (he σ x)).trans (he' σ _),hu.pullback hf⟩
  prepend ha f hf he U hU := by
    obtain ⟨k,hk,he',hv⟩ := h
    obtain ⟨n,g,hg,hg',hu⟩ := hU
    refine ⟨n+1,fun x => ⟨g x,k (f x)⟩,hg.segreMk (hk.comp hf),?_,?_⟩
    · intro σ x
      rw [origin.power_act_succ B origin_stable hb]
      exact ProjectiveModel.Product.ext (hg' σ x) ((congrArg k (he σ x)).trans (he' σ _))
    rw [origin.joint_succ B W n]
    exact representation_plus (U := pullback (hk.comp hf) W)
      (W := pullback hg (origin.joint B W n)) (U' := pullback hf ellipticEnd) (W' := U) (hv.pullback hf) hu

theorem PointPowers.family (h : PointPowers W) (hW : HasLegendre hb W) : hW.family.PointTest := by
  rintro A ha U ⟨n,f,hf,he,hu⟩
  have hs := origin.power_stable B origin_stable hb n
  have hd := hf.imageClosure_defined ha hs he (Y := whole A.X) A.M.definedOverAlgebraics_univ
  exact ((h n _ hd).pullback hf ha hs he).representation hu

theorem HasLegendre.arithmeticPowers (hW : HasLegendre hb W) (h : PointPowers W) :
    PairDrop.ArithmeticPowers W := by
  intro n
  let X := origin.power B n
  let U := origin.joint B W n
  let hs : X.M.StableOverAlgebraics := origin.power_stable B origin_stable hb n
  have hr : hW.family.accepts hs (adjoint U) :=
    ⟨n,id,X.M.regular_id,fun _ _ => rfl,U.V.representation_endomorphisms⟩
  have ht := (h.family hW).competitors hr
  change CMSweep.ArithmeticCompetitors U.V.endomorphisms at ht
  simpa only [CMSweep.ArithmeticCompetitors,U.V.endomorphisms_defect] using ht

theorem Separated.iff_pointPowers (h : Separated hb W) (hW : HasLegendre hb W) :
    B.ArithmeticJointFinite W ↔ PointPowers W :=
  ⟨pointPowers_of_joint hb,fun ht => h.powers_iff.mpr (hW.arithmeticPowers ht)⟩

end
end ZilberPink.Coordinates.RankOneProducts
