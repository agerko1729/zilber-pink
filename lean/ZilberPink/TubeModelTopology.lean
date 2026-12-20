import ZilberPink.TubeModelOpen

/-!
# Classical topology of the algebraic total space
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open RelativeLine Energy.Characters

namespace TubeModel

variable {T : ModelObj} {ht : T.M.StableOverAlgebraics} {q : ℕ} (v : Fin q → Site ht)

variable {F : Family T.M.Points q}

/-- The graph coordinates describe exactly the deleted set.
The family's own ordering of this set need not be global. -/
def Presents (F : Family T.M.Points q) :=
  ∀ t, range (fun i => (v i).value t) = ((F.X t).P : Set ℂ)

variable {v} (h : Presents v F)

def slot (z : ℂ) : line.X := AffineLine.of z (by simp)

theorem slot_continuous : Continuous (line.M.point ∘ slot) :=
  (AffineLine.classicalLine ∅).continuous.comp (continuous_id.subtype_mk _)

def toTube (y : (obj v).M.Points) : F.Tube := by
  let u := (obj v).M.value y
  let t := T.M.point u.val.fst
  let z := AffineLine.coord u.val.snd
  refine ⟨(t,z),fun he => ?_⟩
  change z ∈ ((F.X t).P : Set ℂ) at he
  rw [← h t] at he
  obtain ⟨i,hi⟩ := he
  exact u.property i (AffineLine.coord_injective hi)

def fromTube (u : F.Tube) : (obj v).M.Points := by
  refine (obj v).M.point ⟨⟨T.M.value u.val.1,slot u.val.2⟩,fun i hi => ?_⟩
  apply u.property
  rw [← h]
  exact ⟨i,congrArg AffineLine.coord hi⟩

def Presents.homeo : (obj v).M.Points ≃ₜ F.Tube where
  toFun := toTube h
  invFun := fromTube h
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((regular_base v).onPoints.continuous.prodMk
    (continuous_subtype_val.comp ((AffineLine.classicalLine ∅).symm.continuous.comp
      (regular_coordinate v).onPoints.continuous))).subtype_mk _
  continuous_invFun := by
    apply ((T.product line).M.sameCoordinates_restrictOpen (region_open v)).isEmbedding_points.isInducing.continuous_iff.mpr
    exact (T.M.continuous_pairPoint line.M).comp
      ((continuous_fst.comp continuous_subtype_val).prodMk (slot_continuous.comp (continuous_snd.comp continuous_subtype_val)))

end TubeModel
end
end ZilberPink.Coordinates
