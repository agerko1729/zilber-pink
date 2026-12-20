import ZilberPink.TangentMotionPolynomial
import ZilberPink.TangentMotionProjection

/-!
# An intrinsic linear condition on just the polynomial equation coefficients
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

open Specialization

abbrev BareIndex (d : Fin r → ℤ) (l : ℕ) := Fin (l+1) ⊕ Columns d ((l:ℤ)-1)

def slot (d : Fin r → ℤ) (l : ℕ) (j : Fin (Fintype.card (BareIndex d l))) : Slots d l :=
  Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) ((Fintype.equivFin _).symm j)

def coefficientTuple (w : Space d l) := w ∘ slot d l

theorem parts_eq {w v : Space d l} (he : coefficientTuple w = coefficientTuple v) :
    scalarPart w = scalarPart v ∧ matrixPart w = matrixPart v := by
  have h (i : BareIndex d l) := congrFun he (Fintype.equivFin _ i)
  simp only [coefficientTuple,Function.comp_apply,slot,Equiv.symm_apply_apply] at h
  exact ⟨Finset.sum_congr rfl (fun i _ => congrArg (Polynomial.monomial _) (h (.inl i))),
    congrArg build (funext fun j => h (.inr j))⟩

/-- On the affine space of coefficients of the denominator and
numerator, take the common kernel of the differentials of all
algebraic-coefficient polynomial relations at the given tuple.
Every direction in this space must admit a polynomial correction. -/
def SolvableTangents (P : Finset ℂ) (w : Space d l) : Prop :=
  ∀ a : Space d l, coefficientTuple a ∈ relationTangent (coefficientTuple w) →
    ∃ Q, Profile d P.card Q ∧ operator P (matrixPart w) Q = velocity (scalarPart w) (matrixPart w) a

theorem solvableTangents_congr {w v : Space d l} (he : coefficientTuple w = coefficientTuple v) :
    SolvableTangents P w ↔ SolvableTangents P v := by
  obtain ⟨hs,hm⟩ := parts_eq he
  unfold SolvableTangents
  rw [he,hs,hm]

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
