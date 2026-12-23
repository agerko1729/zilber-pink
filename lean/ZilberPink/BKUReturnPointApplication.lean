import ZilberPink.BKUReturnSweepStep
import ZilberPink.BKUReturnPointTransfer
import ZilberPink.BKUReturnFinite

/-! The mixed power test suffices for the original system. -/

/-!
## Point tests on the powers of a single system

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

/-!
## Adjoining a single external Legendre factor

Converting each summand to its endomorphisms and adding one
independent Legendre slot gives a single system whose ordinary
powers support all the elliptic detectors.
-/

namespace ZilberPink.Coordinates.RankOneProducts

open Set ModelObj WeightedVariation MovingField Legendre.Factors
noncomputable section
variable {B : ModelObj} (hb : B.M.StableOverAlgebraics) {w : ℤ} (L : List (WeightedVariation B.M w))

def withLegendre : WeightedVariation (B.product line).M 0 :=
  (pullback (B.M.regular_snd line.M) ellipticEnd).plus (pullback (B.M.regular_fst line.M) (sum (L.map adjoint)))

theorem withLegendre_section : HasLegendre (B := B.product line)
    (B.M.stableOverAlgebraics_segre line.M hb stable_line) (withLegendre L) := by
  let z := Classical.arbitrary B.X
  obtain ⟨j,hj⟩ := Segre.exists_nonzero (B.M.nonzero z)
  obtain ⟨x,_,_,_,hx⟩ := hb.exists_algebraicPoint_in_chart B.M.definedOverAlgebraics_univ (mem_univ z) hj Filter.univ_mem
  let f := B.M.regular_mk_left line.M x
  refine ⟨_,f,?_,?_⟩
  · intro σ y
    have hh : (⟨x,stable_line.act σ y⟩ : B.M.Product line.M) = ⟨hb.act σ x, stable_line.act σ y⟩ :=
      ProjectiveModel.Product.ext (hb.act_of_algebraicPoint σ hx).symm rfl
    exact hh.trans (B.M.act_segre line.M hb stable_line σ ⟨x,y⟩).symm
  exact (left (B := B.product line) (pullback (B.M.regular_snd line.M) ellipticEnd)
    (pullback (B.M.regular_fst line.M) (sum (L.map adjoint)))).pullback f

theorem withLegendre_separated (hL : ∀ U ∈ L, U.V.data.a (whole B.X) ≤ 1 ∨ U.V.data.p (whole B.X) = 0) :
    Separated (B := B.product line) (B.M.stableOverAlgebraics_segre line.M hb stable_line) (withLegendre L) := by
  let A := B.product line
  let ha : A.M.StableOverAlgebraics := B.M.stableOverAlgebraics_segre line.M hb stable_line
  let p := B.M.regular_fst line.M
  let q := B.M.regular_snd line.M
  have he : Origin ha (pullback q ellipticEnd) :=
    elliptic_origin.pull q (fun σ x => congrArg ProjectiveModel.Product.snd (B.M.act_segre line.M hb stable_line σ x))
  apply Separated.plus_origin he
  change Separated ha (pullback p (sum (L.map adjoint)))
  rw [pullback_sum]
  apply Separated.of_small
  intro T hT
  obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hT
  obtain ⟨V,hV,rfl⟩ := List.mem_map.mp hU
  have ho : p.imageClosure (whole A.X) = whole B.X := p.imageClosure_whole
    (show Function.Surjective (fun x : A.X => x.fst) from fun x => ⟨⟨x,Classical.arbitrary _⟩,rfl⟩).denseRange
  rcases hL V hV with h | h
  · left
    change (V.V.endomorphisms.pullback p).data.a (whole A.X) ≤ 1
    rwa [(V.V.endomorphisms.pullback_ranks p B.smooth _).2,ho,V.V.endomorphisms_orbit]
  right
  change (V.V.endomorphisms.pullback p).data.p (whole A.X) = 0
  rwa [V.V.endomorphisms.pullback_period p B.smooth,ho,V.V.endomorphisms_period]

include hb in
theorem withLegendre_iff_pointPowers (hL : ∀ U ∈ L, U.V.data.a (whole B.X) ≤ 1 ∨ U.V.data.p (whole B.X) = 0) :
    (B.product line).ArithmeticJointFinite (withLegendre L) ↔ PointPowers (withLegendre L) :=
  (withLegendre_separated hb L hL).iff_pointPowers (withLegendre_section hb L)

end
end ZilberPink.Coordinates.RankOneProducts

/-! ## Descent to the original system -/

namespace ZilberPink.Coordinates.RankOneProducts

open Set ModelObj WeightedVariation MovingField Legendre.Factors
noncomputable section
variable {A B : ModelObj} (ha : A.M.StableOverAlgebraics) (hb : B.M.StableOverAlgebraics) {w : ℤ}

include ha hb in
private theorem joint_pull {V : WeightedVariation A.M w} {f : B.X → A.X}
    (hf : B.M.RegularInCharts A.M f) (h : A.ArithmeticJointFinite V) :
    B.ArithmeticJointFinite (pullback hf V) := by
  apply (B.arithmeticJointFinite_iff_ofFn _ hb).mpr
  intro D n g hg
  exact D.finiteOptima_ofFn A V (fun i => f ∘ g i) (fun i => hf.comp (hg i)) ha h

variable (L : List (WeightedVariation B.M w))

include hb in
theorem joint_of_withLegendre (h : (B.product line).ArithmeticJointFinite (withLegendre L)) :
    B.ArithmeticJointFinite (sum L) := by
  let A := B.product line
  let ha : A.M.StableOverAlgebraics := B.M.stableOverAlgebraics_segre line.M hb stable_line
  let f := B.M.regular_mk_right line.M (Classical.arbitrary line.X)
  have hf := joint_pull ha hb f h
  have hr : (pullback f (withLegendre L)).V.LocalHodgeRepresentation (sum (L.map adjoint)).V :=
    (right (B := A) (pullback (B.M.regular_snd line.M) ellipticEnd)
      (pullback (B.M.regular_fst line.M) (sum (L.map adjoint)))).pullback f
  exact (joint_adjoint_iff hb L).mpr (B.arithmeticJointFinite_of_representation hb _ _ hr hf)

include hb in
theorem joint_of_legendre_points (hL : ∀ U ∈ L, U.V.data.a (whole B.X) ≤ 1 ∨ U.V.data.p (whole B.X) = 0)
    (h : PointPowers (withLegendre L)) : B.ArithmeticJointFinite (sum L) :=
  joint_of_withLegendre hb L ((withLegendre_iff_pointPowers hb L hL).mpr h)

include hb in
theorem finite_of_legendre_points (hL : ∀ U ∈ L, U.V.data.a (whole B.X) ≤ 1 ∨ U.V.data.p (whole B.X) = 0)
    (h : PointPowers (withLegendre L)) : (sum L).V.FiniteOptima :=
  finite_of_joint hb (joint_of_legendre_points hb L hL h)

end
end ZilberPink.Coordinates.RankOneProducts
