import ZilberPink.TubeModelFlags
import ZilberPink.LowFamilyGeneric

/-!
# Persistence suffices for an arithmetic realization of the moving monodromy
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

open TubeModel Configuration Equations.Filtered Equations.Filtered.Exceptional
namespace VerticalLift
variable {T : ModelObj} {ht : T.M.StableOverAlgebraics} {v : Fin q → RelativeLine.Site ht}
    {F : Family T.M.Points q} {y : T.M.Points} {V : Variation (AffineLine.model (F.X y).P) r}
    {E : V.MonodromySplit (AffineLine.smooth _) (ClosedFamily.mark (F.X y).w)}
    (L : F.VerticalLift y V E) (h : Presents v F)
    {j : Fin T.n} {s : Fin q → Fin T.n} (hj : ∀ z, T.M.rep z j ≠ 0)
    (hp : ∀ z, deleted s (T.M.chart j z) = (F.X (T.M.point z)).P)

include ht hj hp in
theorem persistent_off_exceptional (hm : F.stationary) (hx : F.arithmeticMark)
    (hy : y ∉ exceptionalParameters T j) : Persistent (E := E) := by
  refine ⟨hm,hx,model_atlas ht T.smooth.2 hj hp,?_⟩
  obtain ⟨A,hA,_,_⟩ := model_patch ht T.smooth.2 hj (P := fun z => (F.X z).P) hp (T.M.value y)
  exact F.interior_off_low hm hx
    ⟨E.moving.variation,E.moving.weighted.weight,rfl,rfl,fun _ => rfl⟩ A (by rw [hA];exact hy)

theorem Persistent.lift (m : Persistent (E := E)) : Nonempty (F.VerticalLift y V E) := by
  letI := T.smooth.2.locPathConnected_points
  apply (F.finite_iff_verticalLift y V E).mp
  apply (F.moving_orbit_iff V E).mp
  apply F.hodge_index.mpr
  exact F.finite_trace_of_possible (fun _ ht => interior_subset (F.propagated m.1 m.2.1 m.2.2.1 m.2.2.2 ht))

include h hj hp in
theorem Persistent.realization (m : Persistent (E := E)) :
    ∃ R : V.MovingLoopRealization (AffineLine.smooth _), R.C = ClosedFamily.plane (F.X y).P ∧
      R.B = obj v := by
  obtain ⟨L⟩ := m.lift
  obtain ⟨R,h₁,h₂,_⟩ := L.exists_realization h (L.hasFlags_of_persistent h hj hp m)
  exact ⟨R,h₁,h₂⟩

end VerticalLift

end Family
end
end ZilberPink.Energy.Characters
