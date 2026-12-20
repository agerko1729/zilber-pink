import ZilberPink.ScalarParameters
import ZilberPink.AnalyticZeroSet

/-!
# Embedding the smaller open by its translated parameters
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ScalarChart

open MvPolynomial
variable {A : ModelObj} (F : ScalarChart A)

open Legendre.NeatMarker
variable (v : Index A → ℂ) [IrreducibleSpace (F.source v)]

open Topology

def input (u : (F.base v).M.Points) (i : Index A) : valid :=
  ⟨F.g v i ((F.base v).M.value u),((F.base v).M.value u).property.2 i⟩

theorem continuous_input : Continuous (F.input v) :=
  continuous_pi fun i => (F.continuous_g v i).subtype_mk _

def recover (w : Index A → valid) (i : Fin (A.n+1)) := (w (i,0)).val - v (i,0)

theorem continuous_recover : Continuous (recover v) := by
  unfold recover
  fun_prop

theorem recover_input (u : (F.base v).M.Points) : recover v (F.input v u) = F.scalar ((F.base v).M.value u).val :=
  funext fun _ => add_sub_cancel_right _ _

def project (w : Index A → valid) (i : Fin A.n) := recover v w i.succ

theorem continuous_project : Continuous (project v) := by unfold project recover; fun_prop

theorem project_input (u : (F.base v).M.Points) :
    project v (F.input v u) = (F.base v).M.chart F.j ((F.base v).M.value u) :=
  funext fun i => congrFun (F.recover_input v u) i.succ

theorem embedding_input : IsEmbedding (F.input v) := by
  let B := F.base v
  let f := B.M.chart F.j ∘ B.M.value
  have he : project v ∘ F.input v = f := funext (F.project_input v)
  apply IsEmbedding.of_comp (F.continuous_input v) (continuous_project v)
  rw [he]
  refine ⟨isInducing_iff_nhds.mpr fun u => ?_,?_⟩
  · refine le_antisymm (map_le_iff_le_comap.mp (B.M.continuousAt_chart (F.chart_ne v (B.M.value u)))) ?_
    intro S hS
    obtain ⟨U,hU,h⟩ := ((B.M.eventually_point_iff (B.M.value u) (· ∈ S)).mp hS).in_chart (F.chart_ne v _)
    exact mem_comap.mpr ⟨U,hU,fun x hx => h (B.M.value x) (F.chart_ne v _) hx⟩
  intro x y h
  exact congrArg B.M.point (ProjectiveModel.eq_of_chart_eq (F.chart_ne v _) (F.chart_ne v _) h)

end ScalarChart
end
end ZilberPink.Coordinates
