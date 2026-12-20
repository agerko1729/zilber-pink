import ZilberPink.FilteredPolynomialTransfer
import ZilberPink.FreeMarkingChart
import ZilberPink.FramedDataGram

/-!
# Evaluating regular polynomial families over the coefficient chart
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

abbrev Ring (h : ℕ) := MvPolynomial (Fin h) k₀
abbrev FamilyMatrix (h r : ℕ) := PM r (Ring h)

def atBase (T : FamilyMatrix h r) (y : Vec h) : PolMat r := specialize (Specialization.value y) T

def basis (W : Slots d l → Ring h) (y : Vec h) : Space d l := Specialization.value y ∘ W

theorem value_regular (C : Specialization.Chart p n) (D : Ring h) :
    RegularOverAlgebraics C.g (fun t => Specialization.value (source C t) D) :=
  RegularOverAlgebraics.eval_regular (FrameTuple.regular_base h r C.g) D

theorem at_regular (C : Specialization.Chart p n) (D : Polynomial (Ring h)) {x : ℂ} (hx : IsAlgebraic ℚ x) :
    RegularOverAlgebraics C.g (fun t => (D.map (Specialization.value (source C t))).eval x) := by
  let b : k₀ := ⟨x,mem_algebraicClosure_iff.mpr hx⟩
  let z : Ring h := MvPolynomial.C b
  have hz (y : Vec h) : Specialization.value y z = x := MvPolynomial.eval₂_C ..
  refine (value_regular C (D.eval z)).congr (.of_forall fun t => ?_)
  dsimp only
  rw [← hz (source C t),Polynomial.eval_map_apply]

theorem eval_regular (C : Specialization.Chart p n) (B : FamilyMatrix h r) {x : ℂ} (hx : IsAlgebraic ℚ x) :
    ArithmeticKernel.Regular C (fun t => evaluate (atBase B (source C t)) x) :=
  fun i j => at_regular C (B i j) hx

theorem source_specializes (C : Specialization.Chart p n) :
    ∀ᶠ t in 𝓝 0, Specializes (Specialization.value (source C 0)) (Specialization.value (source C t)) := by
  filter_upwards [C.lands] with t ht
  change Specialization.Specializes (base h r (C.g 0)) (base h r (C.g t))
  rw [C.center]
  exact specializes_base ht

theorem scalar_basis (W : Slots d l → Ring h) (y : Vec h) :
    (scalarPart W).map (Specialization.value y) = scalarPart (basis W y) := map_scalarPart _ _

theorem matrix_basis (W : Slots d l → Ring h) (y : Vec h) :
    atBase (matrixPart W) y = matrixPart (basis W y) := map_matrixPart _ _

theorem denominator (C : Specialization.Chart p n) (W : Slots d l → Ring h) (t : Vec n) :
    (scalarPart W).map (Specialization.value (source C t)) = scalarPart (active C (basis W) t) := scalar_basis _ _

theorem numerator (C : Specialization.Chart p n) (W : Slots d l → Ring h) (t : Vec n) :
    atBase (matrixPart W) (source C t) = matrixPart (active C (basis W) t) := matrix_basis _ _

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
