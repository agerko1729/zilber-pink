import Mathlib.RingTheory.Polynomial.Resultant.Basic
import ZilberPink.LocalPacketProduct
import ZilberPink.LocalPacketOrbit

/-!
# Finite plane covers with a simple point above the origin

The outer variable is the projection coordinate.
At the specified prime the whole fiber there
reduces to the origin. The linear coefficient
in the projection direction is a unit locally.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Plane

open Polynomial
noncomputable section
open scoped NumberField

open Separation

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

abbrev fiber (φ : R →+* S) (F : Polynomial (Polynomial R)) (x : S) : Polynomial S :=
  F.eval₂ (mapRingHom φ) (C x)

theorem fiber_map (φ : R →+* S) (ψ : S →+* T) (F : Polynomial (Polynomial R)) (x : S) :
    (fiber φ F x).map ψ = fiber (ψ.comp φ) F (ψ x) := by
  change mapRingHom ψ (F.eval₂ (mapRingHom φ) (C x)) = _
  rw [hom_eval₂]
  have he : (mapRingHom ψ).comp (mapRingHom φ) = mapRingHom (ψ.comp φ) := by
    apply RingHom.ext
    intro q
    exact Polynomial.map_map _ _ _
  rw [he]
  simp only [coe_mapRingHom,Polynomial.map_C,fiber]

theorem fiber_eval (φ : R →+* S) (F : Polynomial (Polynomial R)) (x y : S) :
    (fiber φ F x).eval y = (F.map (eval₂RingHom φ y)).eval x := by
  change evalRingHom y (F.eval₂ (mapRingHom φ) (C x)) = _
  rw [hom_eval₂,eval_map]
  have he : (evalRingHom y).comp (mapRingHom φ) = eval₂RingHom φ y := by
    apply RingHom.ext
    intro q
    exact eval_map _ _
  rw [he,coe_evalRingHom,eval_C]

def normPoly (f : Polynomial R) (F : Polynomial (Polynomial R)) : Polynomial R :=
  (f.map C).resultant F f.natDegree F.natDegree

theorem normPoly_eval (φ : R →+* S) (f : Polynomial R) (F : Polynomial (Polynomial R)) (y : S) :
    ((normPoly f F).map φ).eval y = (f.map φ).resultant (F.map (eval₂RingHom φ y)) f.natDegree F.natDegree := by
  rw [eval_map]
  change eval₂RingHom φ y _ = _
  unfold normPoly
  rw [← resultant_map_map,Polynomial.map_map]
  have he : (eval₂RingHom φ y).comp C = φ := by ext; simp
  rw [he]

abbrev base (E : CoeffField) := coeffMap (algebraMap E ℂ)

structure Ramification {E : CoeffField} (P : Ideal (𝓞 E)) (F : Polynomial (Polynomial (𝓞 E))) (d : ℕ) : Prop where
  pos : 0 < d
  degree : ∀ x : ℂ, (fiber (base E) F x).Monic ∧ (fiber (base E) F x).natDegree = d
  reduced : (F.coeff 0).map (Ideal.Quotient.mk P) = X^d
  transverse : ∃ q, F.map (evalRingHom 0) = X*q ∧ q.coeff 0 ∉ P

end
end ZilberPink.Precision.LineApprox.LocalPacket.Plane
