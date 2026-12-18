import ZilberPink.Curve
import ZilberPink.GenericImmersion
import ZilberPink.SmoothImmersion

/-!
# Analytic regularity of a supplied image model

A regular point has holomorphic parameters of the dimension of
the model. The parametrization is immersive and its analytic
inverse recovers every nearby point of the model. Thus a chart
on one branch alone does not suffice. This test concerns the
specified embedded model.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n : ℕ} (M : ProjectiveModel X n)

/-- Points admitting no full-dimensional immersed chart of the model germ. -/
def coordinateSingular : Set X :=
  {x | ¬ Nonempty (M.ImmersedPlot (whole X) x (Order.height (whole X)).toNat)}

theorem exists_closed_cover_coordinateSingular :
    ∃ A : Set X, IsClosed A ∧ A ≠ univ ∧ M.coordinateSingular ⊆ A := by
  obtain ⟨A, hA, hn, hreg⟩ := M.generic_immersedPlot (whole X)
  refine ⟨A, hA, fun he => hn (he ▸ subset_univ _), ?_⟩
  exact fun x hx => by_contra fun h => hx (hreg x (mem_univ x) h)

theorem closure_coordinateSingular_ne_univ : closure M.coordinateSingular ≠ univ := by
  obtain ⟨A, hA, hn, hs⟩ := M.exists_closed_cover_coordinateSingular
  exact fun he => hn (univ_subset_iff.mp (he ▸ closure_minimal hs hA))

theorem coordinateSingular_eq_empty (hs : M.Smooth) : M.coordinateSingular = ∅ :=
  eq_empty_of_forall_notMem (fun x hx => hx (SmoothOfDim.immersedPlot hs.2 x))

/-- On models of dimension at most one the test is finite. -/
theorem finite_coordinateSingular (hd : sdim (whole X) ≤ 1) :
    M.coordinateSingular.Finite := by
  letI := M.t1
  letI := M.noetherian
  obtain ⟨A, hA, hn, hs⟩ := M.exists_closed_cover_coordinateSingular
  have hi : Function.Injective (ZilberPink.point : X → Subvariety X) := by
    intro x y he
    exact singleton_injective (congrArg (fun Z : Subvariety X => (Z : Set X)) he)
  have hf := finite_inside_curve (M.height_lt_top (whole X)) hd hA hn
  exact (hf.preimage hi.injOn).subset fun _ h => singleton_subset_iff.mpr (hs h)

theorem isClosed_coordinateSingular_curve (hd : sdim (whole X) ≤ 1) :
    IsClosed M.coordinateSingular := by
  letI := M.t1
  exact (M.finite_coordinateSingular hd).isClosed

end ZilberPink.Coordinates.ProjectiveModel
