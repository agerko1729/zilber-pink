import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Localization.Integral
import ZilberPink.TupleChart
import ZilberPink.TupleOrbits

/-!
# A primitive element for auxiliary coordinates

Add independent coordinates to the marked parameter. After clearing denominators,
one integral primitive element recovers all coordinates of the prescribed tuple.
-/

namespace ZilberPink.Specialization
open Coordinates Set
noncomputable section

local notation "K" => algebraicClosure ℚ ℂ
variable {n l t : ℕ}

abbrev ParamPoly (n : ℕ) := MvPolynomial (Fin n) K
abbrev tupleField (x : Vec n) := IntermediateField.adjoin K (range x)

def fieldValue (x : Vec n) : ParamPoly n →+* tupleField x :=
  (value x).codRestrict (tupleField x) (fun p => by
    apply IntermediateField.algebra_adjoin_le_adjoin K _
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p, rfl⟩)

theorem eval_fieldValue (x : Vec n) (z : ℂ) (p : Polynomial (ParamPoly n)) :
    Polynomial.aeval z (p.map (fieldValue x)) = p.eval₂ (value x) z := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rfl

/-- At a parameter with algebraically independent extra coordinates,
those coordinates remain unrestricted under specialization. -/
theorem specializes_append_free {v w : Vec n} {a : Vec l}
    (ha : AlgebraicIndependent (tupleField v) a) (h : Specializes v w) (b : Vec l) :
    Specializes (Fin.append v a) (Fin.append w b) := by
  open MvPolynomial in
  let T : ParamPoly (n+l) →+* MvPolynomial (Fin l) (ParamPoly n) :=
    eval₂Hom (C.comp C) (Fin.append (C ∘ X) X)
  have he (x : Vec n) (z : Vec l) (p : ParamPoly (n+l)) :
      eval₂ (value x) z (T p) = value (Fin.append x z) p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [T, value]
    | add p q hp hq => rw [map_add, eval₂_add, hp, hq, map_add]
    | mul_X p i hp =>
      rw [map_mul, eval₂_mul, hp, map_mul]
      induction i using Fin.addCases <;> simp [T, value]
  intro p hp
  have hm : MvPolynomial.map (fieldValue v) (T p) = 0 := by
    apply ha
    rw [map_zero, aeval_def, eval₂_map]
    exact (he v a p).trans hp
  have hw : MvPolynomial.map (value w) (T p) = 0 := by
    ext i
    rw [coeff_map, coeff_zero]
    apply h
    have hi := congrArg (coeff i) hm
    rw [coeff_map, coeff_zero] at hi
    exact congrArg Subtype.val hi
  change value (Fin.append w b) p = 0
  rw [←he, eval₂_eq_eval_map, hw, map_zero]

structure PrimitiveCoordinates (v : Vec n) (y : Vec t) where
  l : ℕ
  a : Vec l
  independent : AlgebraicIndependent (tupleField v) a
  θ : ℂ
  integral : IsIntegral (tupleField (Fin.append v a)) θ
  poly : Polynomial (ParamPoly (n+l))
  monic : poly.Monic
  minimal : poly.map (fieldValue (Fin.append v a)) = minpoly (tupleField (Fin.append v a)) θ
  den : ParamPoly (n+l)
  num : Fin t → Polynomial (ParamPoly (n+l))
  den_ne : value (Fin.append v a) den ≠ 0
  represents : ∀ j, (num j).eval₂ (value (Fin.append v a)) θ = value (Fin.append v a) den * y j

namespace PrimitiveCoordinates
variable {v : Vec n} {y : Vec t} (D : PrimitiveCoordinates v y)

abbrev arg (w : Vec n) := Fin.append w D.a
def read (w : Vec n) (z : ℂ) : Vec t :=
  fun j => (D.num j).eval₂ (value (D.arg w)) z / value (D.arg w) D.den

theorem specializes {w : Vec n} (h : Specializes v w) : Specializes (D.arg v) (D.arg w) :=
  specializes_append_free D.independent h _

theorem read_self : D.read v D.θ = y := by
  funext j
  rw [read, D.represents, mul_div_cancel_left₀ _ D.den_ne]

theorem leading_ne : value (D.arg v) D.poly.leadingCoeff ≠ 0 := by
  rw [D.monic.leadingCoeff, map_one]
  exact one_ne_zero

theorem root : D.poly.eval₂ (value (D.arg v)) D.θ = 0 := by
  rw [←eval_fieldValue, D.minimal, minpoly.aeval]

theorem simple (z : ℂ) (hz : D.poly.eval₂ (value (D.arg v)) z = 0) :
    D.poly.derivative.eval₂ (value (D.arg v)) z ≠ 0 := by
  rw [←eval_fieldValue, D.minimal] at hz
  rw [←eval_fieldValue,←Polynomial.derivative_map, D.minimal]
  exact (minpoly.irreducible D.integral).separable.aeval_derivative_ne_zero hz

theorem conjugate (z : ℂ) (hz : D.poly.eval₂ (value (D.arg v)) z = 0) :
    ∃ σ : ArithmeticAut, σ ∘ v = v ∧ σ ∘ y = D.read v z := by
  rw [←eval_fieldValue, D.minimal] at hz
  have he := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible D.integral) hz (minpoly.monic D.integral)
  have hh (p : Polynomial (ParamPoly (n+D.l))) :
      p.eval₂ (value (D.arg v)) D.θ = 0 ↔ p.eval₂ (value (D.arg v)) z = 0 := by
    rw [←eval_fieldValue,←eval_fieldValue,←minpoly.dvd_iff,←minpoly.dvd_iff, he]
  obtain ⟨σ, hσ⟩ := exists_arithmeticAut (cons_of_transfer fun p => (hh p).mp)
    (cons_of_transfer fun p => (hh p).mpr)
  have hθ : σ D.θ = z := congrFun hσ 0
  have hu : σ ∘ D.arg v = D.arg v := funext fun i => congrFun hσ i.succ
  refine ⟨σ, funext fun i => ?_, ?_⟩
  · simpa only [Function.comp_apply, arg, Fin.append_left] using congrFun hu (Fin.castAdd D.l i)
  have hf : σ.toRingHom.comp (value (D.arg v)) = value (D.arg v) := by
    have ht : σ.toRingHom.comp (algebraMap K ℂ) = algebraMap K ℂ := RingHom.ext σ.commutes
    apply RingHom.ext
    intro p
    change σ.toRingHom (MvPolynomial.eval₂ _ _ p) = _
    rw [MvPolynomial.eval₂_comp_left, ht, show σ.toRingHom ∘ D.arg v = D.arg v from hu]
    rfl
  funext j
  change σ.toRingHom (y j) = _
  rw [←congrFun D.read_self j, read, map_div₀, Polynomial.hom_eval₂, hf]
  rw [show σ.toRingHom D.θ = z from hθ, show σ.toRingHom (value (D.arg v) D.den) = _ from DFunLike.congr_fun hf D.den]
  rfl

end PrimitiveCoordinates
end
end ZilberPink.Specialization

namespace ZilberPink.Specialization
open Coordinates Set
noncomputable section
variable {n t : ℕ}
local notation "K" => algebraicClosure ℚ ℂ

private theorem auxiliary (v : Vec n) (y : Vec t) :
    ∃ (l : ℕ) (a : Vec l), AlgebraicIndependent (tupleField v) a ∧
      ∀ j, IsIntegral (tupleField (Fin.append v a)) (y j) := by
  classical
  obtain ⟨S, hS⟩ := (AlgebraicIndependent.matroid (tupleField v) ℂ).exists_isBasis (range y)
  obtain ⟨hi, hs, ha⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hS
  letI := ((finite_range y).subset hs).fintype
  let e := (Fintype.equivFin S).symm
  let a := Subtype.val ∘ e
  refine ⟨_, a, hi.comp e e.injective, ?_⟩
  let L := tupleField (Fin.append v a)
  have hL : tupleField v ≤ L := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin K _ ⟨Fin.castAdd _ i, Fin.append_left _ _ _⟩)
  let B := Algebra.adjoin (tupleField v) S
  have hB (z : B) : z.val ∈ L := by
    refine Algebra.adjoin_induction (p := fun w _ => w ∈ L) ?_ (fun c => hL c.property)
      (fun _ _ _ _ => L.add_mem) (fun _ _ _ _ => L.mul_mem) z.property
    intro w hw
    obtain ⟨i, he⟩ := e.surjective ⟨w, hw⟩
    exact IntermediateField.subset_adjoin K _ ⟨Fin.natAdd n i,(Fin.append_right _ _ _).trans (congrArg Subtype.val he)⟩
  let f : B →+* L := B.val.toRingHom.codRestrict L hB
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun x : L => x.val) h)
  intro j
  obtain ⟨p, hp, he⟩ := ha (y j) (mem_range_self j)
  apply IsAlgebraic.isIntegral
  refine ⟨p.map f,(Polynomial.map_ne_zero_iff hf).mpr hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact he

open scoped IntermediateField.algebraAdjoinAdjoin
private abbrev tupleRing (x : Vec n) := Algebra.adjoin K (range x)

private theorem ringValue (x : Vec n) (z : tupleRing x) :
    ∃ p, fieldValue x p = algebraMap (tupleRing x) (tupleField x) z := by
  have hz : z.val ∈ (MvPolynomial.aeval x : ParamPoly n →ₐ[K] ℂ).range :=
    Algebra.adjoin_range_eq_range_aeval K x ▸ z.property
  obtain ⟨p, hp⟩ := hz
  exact ⟨p, Subtype.ext hp⟩

/-- Rescaling by a common denominator preserves primitivity and
makes the minimal polynomial lift to a monic equation. -/
private theorem rescale (x : Vec n) (z : ℂ) (hz : IsIntegral (tupleField x) z) :
    ∃ c : tupleField x, c ≠ 0 ∧ ∃ p : Polynomial (ParamPoly n),
      p.Monic ∧ p.map (fieldValue x) = minpoly (tupleField x) (c • z) := by
  classical
  let L := tupleField x
  let R := tupleRing x
  let M := nonZeroDivisors R
  let q := minpoly L z
  let d := IsLocalization.commonDenom M q.support q.coeff
  let c := algebraMap R L d
  have hc : c ≠ 0 := (IsLocalization.map_units L d).ne_zero
  have hh := IsLocalization.scaleRoots_commonDenom_mem_lifts M q
    (by rw [(minpoly.monic hz).leadingCoeff]; exact one_mem _)
  have hl : minpoly L (c • z) ∈ Polynomial.lifts (fieldValue x) := by
    rw [IsIntegrallyClosed.minpoly_smul hc hz, Polynomial.lifts_iff_coeff_lifts]
    intro i
    obtain ⟨u, hu⟩ := (Polynomial.lifts_iff_coeff_lifts _).mp hh i
    obtain ⟨p, hp⟩ := ringValue x u
    exact ⟨p, hp.trans hu⟩
  obtain ⟨p, hp, _, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (minpoly.monic (hz.smul c))
  exact ⟨c, hc, p, hm, hp⟩

private theorem primitive (x : Vec n) (y : Vec t) (hy : ∀ j, IsIntegral (tupleField x) (y j)) :
    ∃ θ ∈ IntermediateField.adjoin (tupleField x) (range y), IsIntegral (tupleField x) θ ∧ ∃ p : Polynomial (ParamPoly n),
      p.Monic ∧ p.map (fieldValue x) = minpoly (tupleField x) θ ∧
        ∀ j, ∃ q : Polynomial (tupleField x), Polynomial.aeval θ q = y j := by
  let L := tupleField x
  let E := IntermediateField.adjoin L (range y)
  haveI : FiniteDimensional L E := IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨j, rfl⟩; exact hy j)
  obtain ⟨z, hz⟩ := Field.exists_primitive_element L E
  have hz' : IsIntegral L z.val := (IsIntegral.of_finite L z).map E.val
  obtain ⟨c, hc, p, hm, hp⟩ := rescale x z.val hz'
  let u := c • z
  have hu : IntermediateField.adjoin L {u} = ⊤ := by
    apply top_unique
    rw [←hz, IntermediateField.adjoin_le_iff, singleton_subset_iff]
    have h : c⁻¹ • u ∈ IntermediateField.adjoin L {u} := by
      rw [Algebra.smul_def]
      exact (IntermediateField.adjoin L {u}).mul_mem ((IntermediateField.adjoin L {u}).algebraMap_mem _)
        (IntermediateField.subset_adjoin L _ (mem_singleton _))
    simpa only [u, inv_smul_smul₀ hc] using h
  refine ⟨u.val, u.property, hz'.smul c, p, hm, hp, fun j => ?_⟩
  let w : E := ⟨y j, IntermediateField.subset_adjoin L _ (mem_range_self _)⟩
  have hw : w ∈ (IntermediateField.adjoin L {u}).toSubalgebra := by rw [hu]; trivial
  rw [IntermediateField.adjoin_toSubalgebra, Algebra.adjoin_singleton_eq_range_aeval] at hw
  obtain ⟨q, hq⟩ := hw
  refine ⟨q, ?_⟩
  change Polynomial.aeval (E.val u) q = E.val w
  rw [Polynomial.aeval_algHom, AlgHom.comp_apply]
  exact congrArg E.val hq

private theorem clear_polys (x : Vec n) (q : Fin t → Polynomial (tupleField x)) :
    ∃ den : ParamPoly n, value x den ≠ 0 ∧
      ∀ j, ∃ p : Polynomial (ParamPoly n), p.map (fieldValue x) = Polynomial.C (fieldValue x den) * q j := by
  classical
  let L := tupleField x
  let R := tupleRing x
  let M := nonZeroDivisors R
  let s := Finset.univ.biUnion (fun j => (q j).support.image (q j).coeff)
  let d := IsLocalization.commonDenom M s id
  obtain ⟨den, he⟩ := ringValue x d
  have hc : fieldValue x den ≠ 0 := by rw [he]; exact (IsLocalization.map_units L d).ne_zero
  refine ⟨den, fun h => hc (Subtype.ext h), fun j => ?_⟩
  apply (Polynomial.mem_lifts _).mp
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro i
  rw [Polynomial.coeff_C_mul, he]
  by_cases hi : i ∈ (q j).support
  · have hh : (q j).coeff i ∈ s :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ hi⟩
    obtain ⟨p, hp⟩ := ringValue x (IsLocalization.integerMultiple M s id ⟨_, hh⟩)
    refine ⟨p, hp.trans ?_⟩
    rw [IsLocalization.map_integerMultiple, Submonoid.smul_def, Algebra.smul_def]
    rfl
  rw [Polynomial.notMem_support_iff.mp hi, mul_zero]
  exact ⟨0, map_zero _⟩

/-- The root can generate precisely the extension obtained by adjoining
the auxiliary tuple to the field of the augmented parameters. -/
theorem exists_generating_coordinates (v : Vec n) (y : Vec t) :
    ∃ D : PrimitiveCoordinates v y, IntermediateField.adjoin (tupleField (D.arg v)) {D.θ} =
      IntermediateField.adjoin (tupleField (D.arg v)) (range y) := by
  obtain ⟨l, a, ha, h⟩ := auxiliary v y
  let x := Fin.append v a
  obtain ⟨θ, hθ, hi, p, hm, hp, hq⟩ := primitive x y h
  choose q he using hq
  obtain ⟨den, hd, hnum⟩ := clear_polys x q
  choose num hN using hnum
  refine ⟨⟨l, a, ha, θ, hi, p, hm, hp, den, num, hd, fun j => ?_⟩, ?_⟩
  · rw [←eval_fieldValue, hN, map_mul, Polynomial.aeval_C, he]
    rfl
  change IntermediateField.adjoin (tupleField x) {θ} = IntermediateField.adjoin (tupleField x) (range y)
  refine le_antisymm (IntermediateField.adjoin_le_iff.mpr (singleton_subset_iff.mpr hθ))
    (IntermediateField.adjoin_le_iff.mpr ?_)
  rintro _ ⟨j, rfl⟩
  apply IntermediateField.algebra_adjoin_le_adjoin (tupleField x)
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨q j, he j⟩

theorem exists_primitive_coordinates (v : Vec n) (y : Vec t) : Nonempty (PrimitiveCoordinates v y) :=
  ⟨(exists_generating_coordinates v y).choose⟩

end
end ZilberPink.Specialization
