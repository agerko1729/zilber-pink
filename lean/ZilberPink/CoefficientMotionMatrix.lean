import ZilberPink.TangentMotionEntries

/-!
# The unframed polynomial operator as an explicit finite rectangular matrix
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

/-- Drop the initial-value rows of the framed operator. -/
def unframedMatrix (P : Finset ℂ) (w : Space d P.card) :
    Matrix (Columns d (2*(P.card:ℤ)-1)) (Columns d P.card) ℂ :=
  fun i j => testMatrix P d (matrixPart w) 0 (.inl i) j

def unframedResponse (P : Finset ℂ) (w : Space d P.card) :
    Space d P.card →ₗ[ℂ] (Columns d (2*(P.card:ℤ)-1) → ℂ) :=
  let N := velocityLinear d P.card (scalarPart w) (matrixPart w)
  { toFun := fun a => coefficients d _ (N a)
    map_add' := by
      intro a b
      rw [map_add]
      funext i
      exact Polynomial.coeff_add _ _ _
    map_smul' := by
      intro c a
      rw [map_smul]
      funext i
      exact Polynomial.coeff_smul _ _ _ }

theorem unframedMatrix_apply (w : Space d P.card) (a : Columns d P.card → ℂ) :
    (unframedMatrix P w).mulVecLin a =
      coefficients d (2*(P.card:ℤ)-1) (operator P (matrixPart w) (assemble d P.card a)) := by
  funext i
  exact congrFun (testMatrix_apply a (matrixPart w) 0) (.inl i)

theorem polynomial_iff_in_range (w a : Space d P.card) :
    (∃ Q, Profile d P.card Q ∧ operator P (matrixPart w) Q = velocity (scalarPart w) (matrixPart w) a) ↔
      unframedResponse P w a ∈ (unframedMatrix P w).mulVecLin.range := by
  constructor
  · rintro ⟨Q,hQ,h⟩
    refine ⟨coefficients d P.card Q,?_⟩
    rw [unframedMatrix_apply,hQ.assemble_coefficients,h]
    rfl
  rintro ⟨v,hv⟩
  have hp := profile_assemble v
  refine ⟨_,hp,?_⟩
  rw [unframedMatrix_apply] at hv
  change _ = coefficients d _ (velocity (scalarPart w) (matrixPart w) a) at hv
  rw [← (profile_operator (P:=P) (matrix_profile w) hp).assemble_coefficients,hv,
    (velocity_profile w a).assemble_coefficients]

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
