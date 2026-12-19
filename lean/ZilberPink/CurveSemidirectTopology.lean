import ZilberPink.Trace
import ZilberPink.AAICompletion

/-!
# The product topology on the arithmetic semidirect product
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace CurveAction

open SemidirectProduct

variable {F G : Type} [Group F] [Group G] (α : G →* MulAut F)

/-- The split group with its geometric kernel. -/
abbrev Total := SemidirectProduct F G α
abbrev kernel : Subgroup (Total α) := rightHom.ker

def leftEquiv : kernel α ≃* F where
  toFun a := a.val.left
  invFun x := ⟨inl x,rfl⟩
  left_inv a := by
    apply Subtype.ext
    apply SemidirectProduct.ext
    · rfl
    · exact a.property.symm
  right_inv _ := rfl
  map_mul' a b := by
    change a.val.left * α a.val.right b.val.left = _
    rw [show a.val.right = 1 from a.property,map_one]
    rfl

variable [TopologicalSpace F] [TopologicalSpace G]

instance : TopologicalSpace (Total α) := TopologicalSpace.induced equivProd inferInstance

theorem continuous_left : Continuous (fun g : Total α => g.left) :=
  continuous_fst.comp (continuous_induced_dom (f := equivProd))

theorem continuous_right : Continuous (fun g : Total α => g.right) :=
  continuous_snd.comp (continuous_induced_dom (f := equivProd))

theorem continuous_leftEquiv : Continuous (leftEquiv α) := (continuous_left α).comp continuous_subtype_val

theorem continuous_include : Continuous (inr : G →* Total α) :=
  continuous_induced_rng.mpr (continuous_const.prodMk continuous_id)

theorem topological [IsTopologicalGroup F] [IsTopologicalGroup G]
    (h : Continuous (fun t : G × F => α t.1 t.2)) : IsTopologicalGroup (Total α) where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    have l := continuous_left α
    have r := continuous_right α
    exact ((l.comp continuous_fst).mul (h.comp ((r.comp continuous_fst).prodMk (l.comp continuous_snd)))).prodMk
      ((r.comp continuous_fst).mul (r.comp continuous_snd))
  continuous_inv := by
    apply continuous_induced_rng.mpr
    exact (h.comp ((continuous_right α).inv.prodMk (continuous_left α).inv)).prodMk (continuous_right α).inv

end CurveAction

end
end ZilberPink.Coordinates
