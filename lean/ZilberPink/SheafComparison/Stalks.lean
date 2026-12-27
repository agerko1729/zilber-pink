import ZilberPink.ReferenceLattice
import ZilberPink.StalkVariationCharts

/-!
# Integral isomorphisms preserving the Hodge filtration
-/

namespace ZilberPink.Coordinates.Variation
open Filter Set
open scoped Topology
variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

/-- The matrices represent an integral map in the preferred frames.
The condition on transitions says that this map is locally flat.
No equality of the polarizations or order of the labels is required. -/
structure FlatFlagIso (V W : Variation M r) where
  e : X → RationalChange r
  integral : ∀ x, (e x).integral
  weight : V.weight = W.weight
  flags : ∀ x p, step V.label ((e x).l * V.H x x) p = step W.label (W.H x x) p
  flat : ∀ i, M.Near i fun x => ∀ (hv : x ∈ V.patch i) (hw : x ∈ W.patch i),
    e i * V.transition hv (V.covers x) = W.transition hw (W.covers x) * e x

end ZilberPink.Coordinates.Variation

/-!
## From an isomorphism of filtered lattice sheaves to a flat comparison

In two local markings the columns of the stalk map are the
coordinates of the images of basis sections. This gives local
constancy even when the trivializing opens differ.
-/

namespace ZilberPink.Coordinates

open CategoryTheory TopologicalSpace TopCat.Presheaf Opposite Set Filter
open scoped Topology TensorProduct
noncomputable section

namespace LatticeSheaf

variable {B : TopCat.{0}} {S T : B.Sheaf AddCommGrpCat.{0}} (I : S ≅ T)

/-- The actual map on stalks, viewed as an integral linear equivalence. -/
def stalkIso (x : B) : S.presheaf.stalk x ≃ₗ[ℤ] T.presheaf.stalk x :=
  ((TopCat.Sheaf.forget AddCommGrpCat B ⋙ stalkFunctor AddCommGrpCat x).mapIso I).addCommGroupIsoToAddEquiv.toIntLinearEquiv

/-- Extend the sheaf isomorphism on stalks by complex scalars. -/
def complexIso (x : B) : ComplexStalk S.presheaf x ≃ₗ[ℂ] ComplexStalk T.presheaf x :=
  (stalkIso I x).baseChange ℤ ℂ _ _

variable {r : ℕ} {U V : Opens B} (P : Marking S.presheaf r U) (Q : Marking T.presheaf r V)
    {x : B} (h : x ∈ U) (k : x ∈ V)

private def markedIso : RationalChange.LatticeIso r :=
  ((P.fiber h).trans (stalkIso I x)).trans (Q.fiber k).symm

private theorem marked_apply (v : Fiber r) :
    markedIso I P Q h k v =
      (Q.fiber k).symm (T.presheaf.germ U x h (I.hom.1.app (op U) (P.basisSections v))) := by
  change (Q.fiber k).symm (((stalkFunctor AddCommGrpCat x).map I.hom.1)
    (S.presheaf.germ U x h (P.basisSections v))) = _
  rw [stalkFunctor_map_germ_apply]

private theorem marked_constant :
    ∀ᶠ y in 𝓝 x, ∀ (hy : y ∈ U) (ky : y ∈ V), markedIso I P Q hy ky = markedIso I P Q h k := by
  let b := Pi.basisFun ℤ (Fin r)
  have hu (j : Fin r) := Q.locally_constant k h (I.hom.1.app (op U) (P.basisSections (b j)))
  filter_upwards [eventually_all.mpr hu] with y he hy ky
  apply LinearEquiv.toLinearMap_injective
  apply b.ext
  intro j
  change markedIso I P Q hy ky (b j) = markedIso I P Q h k (b j)
  rw [marked_apply,marked_apply,he j ky hy]

private theorem marked_complex (v : ComplexStalk S.presheaf x) :
    (RationalChange.ofLattice (markedIso I P Q h k)).l.mulVec (P.complexCoordinates h v) =
      Q.complexCoordinates k (complexIso I x v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add v w hv hw => rw [map_add,Matrix.mulVec_add,hv,hw,map_add,map_add]
  | tmul z v =>
    let A := LinearMap.toMatrix' (markedIso I P Q h k).toLinearMap
    have hu : A.mulVec ((P.fiber h).symm v) = (Q.fiber k).symm (stalkIso I x v) := by
      unfold A
      rw [LinearMap.toMatrix'_mulVec]
      change (Q.fiber k).symm (stalkIso I x (P.fiber h ((P.fiber h).symm v))) = _
      rw [LinearEquiv.apply_symm_apply]
    change (A.map (Int.castRingHom ℂ)).mulVec (P.complexCoordinates h (z ⊗ₜ[ℤ] v)) =
      Q.complexCoordinates k (z ⊗ₜ[ℤ] stalkIso I x v)
    ext j
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,Marking.complexCoordinates_tmul,←mul_assoc,←Finset.sum_mul]
    congr 1
    have hh := congrFun hu j
    simp only [Matrix.mulVec,dotProduct] at hh
    change ∑ i, (A j i : ℂ) * ((P.fiber h).symm v i : ℂ) = _
    exact_mod_cast hh

end LatticeSheaf

namespace StalkVariation

open LatticeSheaf
variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (D E : StalkVariation M r) (I : D.lattice ≅ E.lattice)

/-- Only the lattice isomorphism, common weight and intrinsic
filtrations enter the comparison. -/
def flatFlagIso (hw : D.weight = E.weight)
    (hF : ∀ x p, complexIso I x '' (D.F x p : Set _) = (E.F x p : Set _)) :
    Variation.FlatFlagIso D.atlas E.atlas := by
  let A := D.frames
  let B := E.frames
  let g (x : M.analyticBase) := markedIso I (A.marking x) (B.marking x) (A.covers x) (B.covers x)
  let e (x : X) := RationalChange.ofLattice (g (M.point x))
  refine ⟨e,fun x => RationalChange.ofLattice_integral _,hw,?_,?_⟩
  · intro x p
    let z := M.point x
    have ha : step D.atlas.label (D.atlas.H x x) p = A.chartStep D.F z z p :=
      (D.exists_splitting.choose_spec x x (A.covers z)).2 p
    have hb : step E.atlas.label (E.atlas.H x x) p = B.chartStep E.F z z p :=
      (E.exists_splitting.choose_spec x x (B.covers z)).2 p
    rw [show step _ _ p = (e x).l.mulVec '' step D.atlas.label (D.atlas.H x x) p from columnSpace_mul _ _ _,
      ha,hb,A.chartStep_eq D.F (A.covers z),B.chartStep_eq E.F (B.covers z),←hF z p,←image_comp,←image_comp]
    exact congrArg (fun f => f '' (D.F z p : Set _))
      (funext (marked_complex I (A.marking z) (B.marking z) (A.covers z) (B.covers z)))
  intro i
  let z := M.point i
  have hc := marked_constant I (A.marking z) (B.marking z) (A.covers z) (B.covers z)
  refine ((M.eventually_point_iff i _).mp hc).mono fun x hx hv hw' => ?_
  let t := M.point x
  have hi : e i = RationalChange.ofLattice (markedIso I (A.marking z) (B.marking z) hv hw') :=
    congrArg RationalChange.ofLattice (hx hv hw').symm
  apply RationalChange.eq_of_left_eq
  rw [RationalChange.mul_l,RationalChange.mul_l,hi]
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  obtain ⟨v,rfl⟩ := ((A.marking t).complexCoordinates (A.covers t)).surjective w
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
  change _ = ((B.change z t t).map (Int.castRingHom ℂ)).mulVec ((e x).l.mulVec _)
  have ha := A.complex_change hv (A.covers t) v
  have hb := B.complex_change hw' (B.covers t) (complexIso I t v)
  have ht := marked_complex I (A.marking t) (B.marking t) (A.covers t) (B.covers t) v
  have hz := marked_complex I (A.marking z) (B.marking z) hv hw' v
  exact ((congrArg _ ha).trans hz).trans ((congrArg _ ht).trans hb).symm

/-- At the reference point for a level, the comparison matrix
represents precisely the complexified map of the given sheaves. -/
theorem flatFlagIso_apply (hw : D.weight = E.weight)
    (hF : ∀ x p, complexIso I x '' (D.F x p : Set _) = (E.F x p : Set _))
    (x : X) (v : ComplexStalk D.lattice.presheaf (M.point x)) :
    ((D.flatFlagIso E I hw hF).e x).l.mulVec
        ((D.frames.marking (M.point x)).complexCoordinates (D.frames.covers _) v) =
      (E.frames.marking (M.point x)).complexCoordinates (E.frames.covers _) (complexIso I (M.point x) v) :=
  marked_complex I (D.frames.marking (M.point x)) (E.frames.marking (M.point x))
    (D.frames.covers _) (E.frames.covers _) v

end StalkVariation
end
end ZilberPink.Coordinates
