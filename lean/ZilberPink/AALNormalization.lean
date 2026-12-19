import ZilberPink.AALDescent
import ZilberPink.AffineDensity

/-!
# Noether normalization with algebraic coordinate polynomials

Normalize the quotient over the algebraic numbers and extend the
polynomial coordinates to the complex numbers. The monic relations
extend by substitution. A new relation among the coordinates would
give one over the algebraic numbers by affine descent.
-/

namespace ZilberPink.PrimeChart.ArithmeticProjection

open Coordinates Set Function MvPolynomial

noncomputable section

variable {n d : ℕ} (P : Spec n)

abbrev K := algebraicClosure ℚ ℂ

abbrev Forms (n : ℕ) := MvPolynomial (Fin n) K

def inc (n : ℕ) : Forms n →+* Pol n := MvPolynomial.map (algebraMap K ℂ)

def coordinateHom (q : Fin d → Pol n) : Pol d →ₐ[ℂ] Coord P := (coordMap P).comp (bind₁ q)

private theorem injective_coordinates {S : Set (Vec n)} (hS : Invariant S)
    (hP : ∀ p, p ∈ P.asIdeal ↔ ∀ x ∈ S, eval x p = 0)
    {q : Fin d → Pol n} (hq : ∀ i, Algebraic (q i))
    (hi : Injective (coordinateHom P q ∘ inc d)) : Injective (coordinateHom P q) := by
  have he (f : Pol d) : coordinateHom P q f = 0 ↔ ∀ x ∈ values q '' S, eval x f = 0 := by
    change Ideal.Quotient.mk P.asIdeal (bind₁ q f) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem,hP,Set.forall_mem_image]
    have hh (x : Vec n) : eval x (bind₁ q f) = eval (values q x) f := eval₂Hom_bind₁ (RingHom.id ℂ) _ _ _
    simp only [hh]
  intro a b hab
  by_contra hn
  have h := (he (a-b)).mp (by rw [map_sub,hab,sub_self])
  obtain ⟨p,hp,hne,hz⟩ := (hS.image_values hq).nonzero_equation (sub_ne_zero.mpr hn) h
  obtain ⟨t,ht⟩ := Chow.exists_algebraic_lift hp
  change inc d t = p at ht
  have h₀ : t = 0 := hi (by simp only [comp_apply,ht,map_zero,(he p).mpr hz])
  exact hne (by rw [← ht,h₀,map_zero])

private def fromForms : Forms n →+* Coord P := (coordMap P).toRingHom.comp (inc n)

private abbrev B := Forms n ⧸ RingHom.ker (fromForms P)

private def liftForm : B P →+* Coord P := (fromForms P).kerLift

private theorem map_coordinates (g : Forms d →ₐ[K] B P)
    (q : Fin d → Forms n) (hq : ∀ i, Ideal.Quotient.mk (RingHom.ker (fromForms P)) (q i) = g (X i)) :
    ((coordinateHom P (inc n ∘ q)).toRingHom.comp (inc d)) = (liftForm P).comp g.toRingHom := by
  apply RingHom.ext
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
    change coordinateHom P (inc n ∘ q) (inc d (C a)) = liftForm P (g (C a))
    rw [show g (C a) = Ideal.Quotient.mk (RingHom.ker (fromForms P)) (C a) from g.commutes a]
    rw [liftForm,RingHom.kerLift_mk]
    change coordinateHom P (inc n ∘ q) (inc d (C a)) = coordMap P (inc n (C a))
    simp only [inc,MvPolynomial.map_C]
    exact ((coordinateHom P _).commutes _).trans ((coordMap P).commutes _).symm
  | add p r hp hr => rw [map_add,map_add,hp,hr]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp]
    congr 1
    change coordinateHom P (inc n ∘ q) (inc d (X i)) = liftForm P (g (X i))
    rw [← hq,liftForm,RingHom.kerLift_mk]
    simp [coordinateHom,inc,fromForms]

private theorem integral_coordinates (g : Forms d →ₐ[K] B P) (hg : g.IsIntegral)
    (F : Pol d →ₐ[ℂ] Coord P) (h : F.toRingHom.comp (inc d) = (liftForm P).comp g.toRingHom) :
    F.IsIntegral := by
  algebraize [F.toRingHom]
  have hl (z : B P) : IsIntegral (Pol d) (liftForm P z) := by
    obtain ⟨p,hp,he⟩ := hg z
    refine ⟨p.map (inc d),hp.map _,?_⟩
    change (p.map (inc d)).eval₂ F.toRingHom (liftForm P z) = 0
    rw [Polynomial.eval₂_map,h,← Polynomial.hom_eval₂]
    exact (congrArg (liftForm P) he).trans (map_zero _)
  have hi (i : Fin n) : IsIntegral (Pol d) (coordMap P (X i)) := by
    have hz := hl (Ideal.Quotient.mk _ (X i))
    rw [liftForm,RingHom.kerLift_mk] at hz
    change IsIntegral (Pol d) (coordMap P (inc n (X i))) at hz
    rwa [inc,MvPolynomial.map_X] at hz
  intro t
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ P.asIdeal t
  change IsIntegral (Pol d) (coordMap P p)
  induction p using MvPolynomial.induction_on with
  | C a =>
    have he : coordMap P (C a) = algebraMap (Pol d) (Coord P) (C a) :=
      ((coordMap P).commutes a).trans (F.commutes a).symm
    rw [he]
    exact isIntegral_algebraMap
  | add p r hp hr => rw [map_add]; exact hp.add hr
  | mul_X p i hp => rw [map_mul]; exact hp.mul (hi i)

theorem exists_integral_coordinates {S : Set (Vec n)} (hS : Invariant S)
    (hP : ∀ p, p ∈ P.asIdeal ↔ ∀ x ∈ S, eval x p = 0) :
    ∃ (d : ℕ) (q : Fin d → Pol n), (∀ i, Algebraic (q i)) ∧
      Injective (coordinateHom P q) ∧ (coordinateHom P q).IsIntegral := by
  obtain ⟨d,_,g,hi,hg⟩ := exists_integral_inj_algHom_of_quotient (RingHom.ker (fromForms P))
    (RingHom.ker_ne_top _)
  choose q hq using fun i : Fin d => Ideal.Quotient.mkₐ_surjective K (RingHom.ker (fromForms P)) (g (X i))
  have he := map_coordinates P g q hq
  let Q := inc n ∘ q
  have hQ : ∀ i, Algebraic (Q i) := fun i => Chow.algebraic_map (q i)
  refine ⟨d,Q,hQ,injective_coordinates P hS hP hQ ?_,integral_coordinates P g hg _ he⟩
  change Injective ((coordinateHom P Q).toRingHom.comp (inc d))
  rw [he]
  exact (RingHom.kerLift_injective (fromForms P)).comp hi

end
end ZilberPink.PrimeChart.ArithmeticProjection
