import ZilberPink.LowFamilyRecovers
import ZilberPink.LowFamilySegments

/-!
# An atlas for points deleted by coordinate functions on a smooth arithmetic model
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Fuchsian.Infinitesimal.Equations
open ProjectionPatches Filtered.Exceptional

namespace Configuration

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {k n q : ℕ}
    {M : ProjectiveModel X n} {x : X} {j : Fin n} (A : M.ImmersedPlot (whole X) x k)

variable {s : Fin q → Fin n} {P : M.Points → Finset ℂ}

theorem model_patch (hM : M.StableOverAlgebraics) (hs : M.SmoothOfDim k)
    (hj : ∀ z, M.rep z j ≠ 0) (he : ∀ z, deleted s (M.chart j z) = P (M.point z)) (x : X) :
    ∃ E : Patch P (M.point x) k n q, E.D.g E.b = M.chart j x ∧ E.s = s ∧
      ∀ t, E.D.g t = M.chart j (M.value (E.f t)) := by
  obtain ⟨A⟩ := hs.immersedPlot x
  obtain ⟨G,hG⟩ := exists_projection A hM hj
  have hr := (A.plot.analytic_chart (hj (A.g 0))).eventually_analyticAt
  obtain ⟨R,hR,hU⟩ := Metric.mem_nhds_iff.mp (hr.and ((plot_continuous A).and hG))
  let D : ParameterBall k n := ⟨Metric.ball 0 R,Metric.isOpen_ball,convex_ball _ _,
    M.chart j ∘ A.g,G,fun _ h => (hU h).1,fun _ h => (hU h).2.2.1,
    fun _ h => (hU h).2.2.2.1,fun _ h => (hU h).2.2.2.2⟩
  let E : Patch P (M.point x) k n q := ⟨D,0,Metric.mem_ball_self hR,s,M.point ∘ A.g,
    congrArg M.point A.center,fun _ h => (hU h).2.1,range_near A,fun t _ => he (A.g t)⟩
  exact ⟨E,congrArg (M.chart j) A.center,rfl,fun _ => rfl⟩

theorem model_atlas (hM : M.StableOverAlgebraics) (hs : M.SmoothOfDim k)
    (hj : ∀ z, M.rep z j ≠ 0) (he : ∀ z, deleted s (M.chart j z) = P (M.point z)) : Atlas P := by
  intro x
  obtain ⟨E,_,_⟩ := model_patch hM hs hj he (M.value x)
  exact ⟨k,n,q,⟨E⟩⟩

theorem model_dense (hM : M.StableOverAlgebraics) (hs : M.SmoothOfDim k)
    (hj : ∀ z, M.rep z j ≠ 0) {A : Set (Vec n)} (ha : LowerDimension.Small k A) :
    Dense {x : M.Points | M.chart j (M.value x) ∉ A} := by
  intro x
  obtain ⟨E,_,_,hE⟩ := model_patch hM hs hj (s := id)
    (P := fun t => deleted id (M.chart j (M.value t))) (fun _ => rfl) (M.value x)
  refine mem_closure_iff_nhds.mpr fun W hW => ?_
  have ht := (E.continuous _ E.member).tendsto
  rw [E.atCenter] at ht
  have hd := (E.D.small ha).dense_complement E.b
  obtain ⟨t,⟨ht,hw⟩,he⟩ := mem_closure_iff_nhds.mp hd _ (inter_mem (E.D.openU.mem_nhds E.member) (ht.eventually hW))
  exact ⟨E.f t,hw,fun h => he ⟨ht,show E.D.g t ∈ A from (hE t).symm ▸ h⟩⟩

end Configuration
end
end ZilberPink.Coordinates
