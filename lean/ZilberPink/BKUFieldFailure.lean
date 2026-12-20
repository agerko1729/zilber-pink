import ZilberPink.BKUFieldShort
import ZilberPink.BKUFieldLinear

/-!
# A first-order arithmetic obstruction supported on one vector
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Function Set Filter
open scoped Topology
noncomputable section

open CovariantRow
variable {X : Type} [TopologicalSpace X] [T1Space X] [IrreducibleSpace X]
    {n r s : ℕ} {M : ProjectiveModel X n} {hM : M.StableOverAlgebraics}
    {x : X} {L : M.ImmersedPlot (whole X) x s} {V : Variation M r}
    (D : V.ArithmeticPatch L) (P : ProjectiveModel.FieldProjection hM L)
    {u : Vec r}

open Specialization
local notation "K" => algebraicClosure ℚ ℂ

def markedColumn (u : Vec r) (t : Vec P.d) :=
  Fin.append (P.C.g t) (D.transported P u t)

/-- The equation is homogeneous and linear in the transported vector.
No a priori degree bound on the base polynomials enters. -/
def LinearFailure (u : Vec r) : Prop :=
  ∃ (i : Fin P.d) (p : Fin r → MvPolynomial (Fin n) K),
    let f := fun t => (fun j => value (P.C.g t) (p j)) ⬝ᵥ D.transported P u t
    f 0 = 0 ∧ along i f 0 ≠ 0

theorem linearFailure_of_not_short (hw : V.weight = 0) (hu : star u = u) (h : u ∈ piece V.label (V.H D.i x) 0)
    (he : ¬ D.ShortSlots P u) : D.LinearFailure P u := by
  obtain ⟨j,l,i,_,_,h₀,hd⟩ := D.field_crossing P hw hu h he
  have hb := (D.fieldEquation P).regular_word (D.regular_flagRow P j) l
  exact ⟨i,FieldLinear.exists_polynomial P.C.analytic (D.solves_transported P u).1 hb h₀ hd⟩

variable {D P}

theorem LinearFailure.non_tangent (h : D.LinearFailure P u) :
    ∃ i, fderiv ℂ (D.markedColumn P u) 0 (Pi.single i 1) ∉ relationTangent (D.markedColumn P u 0) := by
  obtain ⟨i,p,h₀,hd⟩ := h
  exact ⟨i,FieldLinear.not_mem_relationTangent P.C.analytic (D.solves_transported P u).1
    (fun j => RegularOverAlgebraics.polynomial (p j)) h₀ hd⟩

theorem LinearFailure.integer (h : D.LinearFailure P u) :
    ∃ (i : Fin P.d) (q : MvPolynomial (Fin (n+r)) ℤ),
      let f := fun t => ArithmeticDerivation.IntegerRelations.value (D.markedColumn P u t) q
      f 0 = 0 ∧ along i f 0 ≠ 0 := by
  obtain ⟨i,p,h₀,hd⟩ := h
  exact ⟨i,FieldLinear.exists_integer P.C.analytic (D.solves_transported P u).1
    (fun j => RegularOverAlgebraics.polynomial (p j)) h₀ hd⟩

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
