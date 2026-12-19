import ZilberPink.PropagationIndex
import ZilberPink.CharacterProfiniteDegree

/-!
# Conjugating along the two maps on fundamental groups
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.LineRestriction

open Energy.Characters Arithmetic DirectImage

variable {A : ModelObj} (R : A.M.LineRestriction) (x : R.curve.C.X)
    (D : FaithfulSpread A (R.curve.f x)) (E : FaithfulSpread R.curve.C x)
    {q : ℕ} (F : Family E.T.M.Points q)

namespace Transport
variable {R x D E F} (T : Transport R x D E F) {r : ℕ} (V : Variation A.M r)

def i := T.e.toMonoidHom.comp (R.curve.proj.regular.loops x)
def ρ := ((R.variation V).integerPiMatrices (R.curve.proj.f x)).comp T.e.symm.toMonoidHom
def label := F.matrixLabel (E.T.M.point E.b) (T.ρ V)

theorem base_comp (g : E.total) (a : R.curve.C.M.Loops x) :
    R.curve.regular.loops x (E.splitExact.conjugation g a) =
      D.splitExact.conjugation (T.base g) (R.curve.regular.loops x a) := by
  apply D.faithful
  rw [← T.base_fiber,E.splitExact.conjugation_val,map_mul,map_mul,map_inv,
    T.base_fiber,D.splitExact.conjugation_val]

theorem plane_comp (g : E.total) (a : R.curve.C.M.Loops x) :
    T.i (E.splitExact.conjugation g a) =
      (F.splitExact (E.T.M.point E.b)).conjugation (T.plane g) (T.i a) := by
  have h (u) : T.plane (E.toPointedSpread.fiberLoops u) = F.vertical (E.T.M.point E.b) (T.i u) :=
    T.plane_fiber u
  apply F.injective_vertical
  rw [← h,E.splitExact.conjugation_val,map_mul,map_mul,map_inv,h,
    (F.splitExact (E.T.M.point E.b)).conjugation_val]

theorem rep_comp (a : R.curve.C.M.Loops x) :
    T.ρ V (T.i a) = (R.variation V).integerPiMatrices (R.curve.proj.f x) (R.curve.proj.regular.loops x a) :=
  congrArg ((R.variation V).integerPiMatrices _) (T.e.symm_apply_apply _)

end Transport

end ProjectiveModel.LineRestriction

end
end ZilberPink.Coordinates
