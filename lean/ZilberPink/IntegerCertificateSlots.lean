import ZilberPink.IntegerRelationsGraph
import ZilberPink.CoefficientMotionRank

/-!
# Integer indeterminates for an unframed normalized differential equation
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

abbrev size (d : Fin r → ℤ) (l : ℕ) := Fintype.card (BareIndex d l)
abbrev ZPoly (d : Fin r → ℤ) (l : ℕ) := MvPolynomial (Fin (size d l)) ℤ
abbrev ZRelations (d : Fin r → ℤ) (l : ℕ) := Fin (size d l) → ZPoly d l

def indeterminates (d : Fin r → ℤ) (l : ℕ) : Slots d l → ZPoly d l
  | .inl i => MvPolynomial.X (Fintype.equivFin _ (.inl i : BareIndex d l))
  | .inr (.inl i) => MvPolynomial.X (Fintype.equivFin _ (.inr i : BareIndex d l))
  | .inr (.inr _) => 0

def val (w : Space d l) : ZPoly d l →+* ℂ := value (coefficientTuple w)

/-- Relations over the integers of only the denominator and numerator. -/
def ideal (w : Space d l) := RingHom.ker (val w)

theorem indeterminates_slot (i : Fin (size d l)) : indeterminates d l (slot d l i) = MvPolynomial.X i := by
  let e := Fintype.equivFin (BareIndex d l)
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j <;> simp [e,slot,indeterminates]

theorem specializes (w : Space d l) : coefficientTuple (val w ∘ indeterminates d l) = coefficientTuple w := by
  funext i
  change val w (indeterminates d l (slot d l i)) = _
  rw [indeterminates_slot]
  exact MvPolynomial.aeval_X _ _

theorem parts (w : Space d l) : (scalarPart (indeterminates d l)).map (val w) = scalarPart w ∧
    specialize (val w) (matrixPart (indeterminates d l)) = matrixPart w := by
  rw [map_scalarPart,map_matrixPart]
  exact parts_eq (specializes w)

abbrev Output (d : Fin r → ℤ) (l : ℕ) := Columns d (2*(l:ℤ)-1)

def correction (d : Fin r → ℤ) (l : ℕ) : Matrix (Output d l) (Columns d l) (ZPoly d l) :=
  fun i j => matrix d l (scalarPart (indeterminates d l)) (matrixPart (indeterminates d l)) 0 (.inl i) j

theorem correction_eval (w : Space d P.card) (hs : scalarPart w = polePolynomial P) :
    (correction d P.card).map (val w) = unframedMatrix P w := by
  have h := map_matrix (d:=d) (val w) (scalarPart (indeterminates d P.card)) (matrixPart (indeterminates d P.card)) 0
    ((parts w).1.trans hs)
  rw [(parts w).2,map_zero] at h
  exact Matrix.ext fun i j => congrFun (congrFun h (.inl i)) j
end IntegerCertificate

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
