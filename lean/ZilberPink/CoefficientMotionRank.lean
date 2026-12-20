import ZilberPink.CoefficientMotionMatrix
import ZilberPink.ZOTangent

/-!
# A finite Jacobian rank certificate for the trace test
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

open Specialization Precision Module

abbrev Relations (d : Fin r → ℤ) (l : ℕ) :=
  let k := Fintype.card (BareIndex d l)
  Fin k → MvPolynomial (Fin k) ℂ

def validRelations (w : Space d l) (g : Relations d l) : Prop :=
  ∀ i, (∀ e, IsAlgebraic ℚ ((g i).coeff e)) ∧ MvPolynomial.eval (coefficientTuple w) (g i) = 0

def tupleMap (d : Fin r → ℤ) (l : ℕ) : Space d l →ₗ[ℂ] Vec (Fintype.card (BareIndex d l)) where
  toFun := coefficientTuple
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def jacobianMap (w : Space d l) (g : Relations d l) :=
  (Locus.atPoint g (coefficientTuple w)).mulVecLin.comp (tupleMap d l)

theorem mem_jacobian_ker (w : Space d l) (g : Relations d l) (v : Space d l) :
    v ∈ (jacobianMap w g).ker ↔
      ∀ i, fderiv ℂ (fun z => MvPolynomial.eval z (g i)) (coefficientTuple w) (coefficientTuple v) = 0 := by
  change (Locus.atPoint g _).mulVec (coefficientTuple v) = 0 ↔ _
  simp only [funext_iff,Pi.zero_apply,Locus.differential]
  rfl

/-- Rank of the correction matrix after appending responses to a basis
of the nullspace of the displayed Jacobian. -/
def augmentedRank (P : Finset ℂ) (w : Space d P.card) (g : Relations d P.card) :=
  finrank ℂ ↥((unframedMatrix P w).mulVecLin.range ⊔ (jacobianMap w g).ker.map (unframedResponse P w))

def RankCertificate (P : Finset ℂ) (w : Space d P.card) : Prop :=
  ∃ g : Relations d P.card, validRelations w g ∧
    augmentedRank P w g = finrank ℂ (unframedMatrix P w).mulVecLin.range

theorem solvable_iff_certificate (w : Space d P.card) : SolvableTangents P w ↔ RankCertificate P w := by
  let L := (unframedMatrix P w).mulVecLin.range
  constructor
  · intro h
    obtain ⟨g,hg,he⟩ := finite_tangent_equations (coefficientTuple w)
    have ht : (jacobianMap w g).ker.map (unframedResponse P w) ≤ L := by
      rintro _ ⟨a,ha,rfl⟩
      apply (polynomial_iff_in_range w a).mp
      exact h a ((he _).mpr ((mem_jacobian_ker w g a).mp ha))
    refine ⟨g,hg,?_⟩
    unfold augmentedRank
    rw [sup_eq_left.mpr ht]
  rintro ⟨g,hg,he⟩ a ha
  have hu : L = L ⊔ (jacobianMap w g).ker.map (unframedResponse P w) :=
    Submodule.eq_of_le_of_finrank_le le_sup_left he.le
  have hv : a ∈ (jacobianMap w g).ker :=
    (mem_jacobian_ker w g a).mpr fun i => (mem_relationTangent _ _).mp ha _ (hg i).1 (hg i).2
  apply (polynomial_iff_in_range w a).mpr
  exact (sup_eq_left.mp hu.symm) ⟨a,hv,rfl⟩

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
