import ZilberPink.IntegerCertificateResponse
import ZilberPink.IntegerCertificateIdeal
import ZilberPink.IntegerRelationsTangent
import ZilberPink.CoefficientMotionConclusion

/-!
# The integrality of conjugate loop traces depends only on one ideal over the integers
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

namespace IntegerCertificate
open ArithmeticDerivation.IntegerRelations

open Specialization ScottMotion

/-- A certificate defined entirely over a polynomial ring over the
integers. Only ideal membership and a single nonmembership are needed. -/
def Accepts (d : Fin r → ℤ) (l : ℕ) (I : Ideal (ZPoly d l)) : Prop :=
  ∃ g : ZRelations d l, (∀ i, g i ∈ I) ∧
    LinearCertificate.OverIdeal (jacobian g) (response d l) (correction d l) I

theorem factors_iff (w : Space d P.card) (hs : scalarPart w = polePolynomial P) (g : ZRelations d P.card) :
    LinearCertificate.OverIdeal (jacobian g) (response d P.card) (correction d P.card) (ideal w) ↔
      (jacobianMap w (lift ∘ g)).ker.map (unframedResponse P w) ≤ (unframedMatrix P w).mulVecLin.range := by
  rw [ideal,LinearCertificate.overIdeal_iff,correction_eval w hs,response_eval,jacobian_eval]

theorem accepts_iff (w : Space d P.card) (hs : scalarPart w = polePolynomial P) :
    Accepts d P.card (ideal w) ↔ SolvableTangents P w := by
  constructor
  · rintro ⟨g,hg,h⟩ a ha
    have ht : a ∈ (jacobianMap w (lift ∘ g)).ker := by
      refine (mem_jacobian_ker _ _ _).mpr fun i => (mem_relationTangent _ _).mp ha _ (algebraic_lift (g i)) ?_
      exact (eval_lift (g i) _).trans (hg i)
    exact (polynomial_iff_in_range w a).mpr ((factors_iff w hs g).mp h ⟨a,ht,rfl⟩)
  intro h
  obtain ⟨g,hg,he⟩ := finite_integer_equations (coefficientTuple w)
  refine ⟨g,hg,(factors_iff w hs g).mpr ?_⟩
  rintro _ ⟨a,ha,rfl⟩
  apply (polynomial_iff_in_range w a).mp
  exact h a ((he _).mpr ((mem_jacobian_ker _ _ _).mp ha))

theorem certificate_iff (w : Space d P.card) (hs : scalarPart w = polePolynomial P) :
    RankCertificate P w ↔ Accepts d P.card (ideal w) :=
  (solvable_iff_certificate w).symm.trans (accepts_iff w hs).symm

theorem integral_iff {w : Space d P.card}
    (C : Realization V (fun t => system d P.card (w,t))) (hs : scalarPart w = polePolynomial P)
    (hn : NormalSplit P (fun t => system d P.card (w,t)) d) :
    IntegralSpectra P (fun t => system d P.card (w,t)) ↔ Accepts d P.card (ideal w) :=
  (integral_iff_certificate C hs hn).trans (certificate_iff w hs)
end IntegerCertificate

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
