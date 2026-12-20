import ZilberPink.TubeModelTopology
import ZilberPink.LowFamilyPaths
import ZilberPink.ArithmeticLinePlane

/-!
# Regular inclusion of each fiber and of a constant marking
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open RelativeLine Energy.Characters

namespace TubeModel

variable {T : ModelObj} {ht : T.M.StableOverAlgebraics} {q : ℕ} (v : Fin q → Site ht)

variable {F : Family T.M.Points q}

variable {v} (h : Presents v F) (t : T.M.Points)

def Presents.fiber (x : AffineLine.Space (F.X t).P) : (obj v).X :=
  (obj v).M.value (fromTube h (F.inclusion t (AffineLine.planePoint x)))

theorem Presents.fiber_regular : (AffineLine.model (F.X t).P).RegularInCharts (obj v).M (h.fiber t) := by
  let M := AffineLine.model (F.X t).P
  have hi : M.SameCoordinates line.M (slot ∘ AffineLine.coord) :=
    fun _ => ⟨1,one_ne_zero,(one_smul _ _).symm⟩
  exact (T.M.regular_mk_left line.M (T.M.value t)).comp hi.regular

theorem Presents.fiber_eq (x : PathCover.punctured (F.X t).P) :
    h.homeo ((h.fiber_regular t).onPoints (AffineLine.classicalLine _ x)) = F.inclusion t x := rfl

def Presents.sectionMap (x : T.X) : (obj v).X :=
  (obj v).M.value (fromTube h (F.mark (T.M.point x)))

theorem Presents.section_regular (hm : F.stationary) :
    T.M.RegularInCharts (obj v).M h.sectionMap := by
  let t := T.M.point (Classical.arbitrary T.X)
  have he : (fun x => (h.sectionMap x).val) =
      (fun x => (⟨x,slot (F.X t).w.val⟩ : T.M.Product line.M)) := by
    funext x
    exact congrArg (fun z => (⟨x,slot z⟩ : T.M.Product line.M)) (hm _ _)
  change T.M.RegularInCharts (T.M.segre line.M) (fun x => (h.sectionMap x).val)
  rw [he]
  exact T.M.regular_mk_right line.M _

theorem Presents.section_eq (x : T.M.Points) :
    h.homeo ((obj v).M.point (h.sectionMap (T.M.value x))) = F.mark x := rfl

end TubeModel
end
end ZilberPink.Coordinates
