import ZilberPink.EllipticModularGraphs
import ZilberPink.EllipticModularValues
import ZilberPink.EllipticFactorFiber
import ZilberPink.CMSeparateParameters

/-!
# Simultaneous lifts to Legendre parameters

The correspondence defined by equality of the classical modular
invariants is closed and has finite, nonempty fibers over the entire base.
-/

namespace ZilberPink.Coordinates.UpperCharts

open Set Legendre

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}

theorem meromorphicEnds_jValue (U : UpperCharts M) (hs : M.Smooth) : M.MeromorphicEnds U.jValue :=
  ProjectiveModel.meromorphicEnds_of_closed_fibers (U.analytic_jValue hs) (U.isClosed_jValue_fiber hs)

theorem isClosed_jValue_graph (U : UpperCharts M) (hs : M.Smooth) : IsClosed (M.scalarGraph U.jValue) :=
  ProjectiveModel.isClosed_scalarGraph (U.analytic_jValue hs) (U.meromorphicEnds_jValue hs)

end ZilberPink.Coordinates.UpperCharts

namespace ZilberPink.Legendre.Factors

open Coordinates Set AffineLine
noncomputable section

variable {S : ModelObj} {k : ℕ} (U : Fin k → UpperCharts S.M)

def modularLifts : Set (S.power line k).X :=
  {y | ∀ i, (U i).jValue (S.param line k y) = jInvariant (coord (S.slot line k i y))}

theorem isClosed_modularLifts : IsClosed (modularLifts U) := by
  let P := PeriodSquare.parameter line.M.regular_id
  have hj : P.charts.jValue = fun x => jInvariant (coord x) :=
    funext fun x => Delta.J_patch _ (P.charts.covers x)
  unfold modularLifts
  rw [setOf_forall]
  apply isClosed_iInter
  intro i
  have h := ProjectiveModel.isClosed_segre_eq ((U i).analytic_jValue S.smooth)
    (P.charts.analytic_jValue line.smooth) ((U i).meromorphicEnds_jValue S.smooth)
    (P.charts.meromorphicEnds_jValue line.smooth)
  rw [hj] at h
  exact h.preimage ((S.param_regular line k).segreMk (S.slot_regular line k i)).continuous

theorem exists_modularLift (x : S.X) : ∃ y ∈ modularLifts U, S.param line k y = x := by
  choose t ht ht' he using fun i => exists_jInvariant ((U i).jValue x)
  let f : Fin k → S.X → line.X := fun i _ => of (t i) (by simp [twice,ht i,ht' i])
  let y := S.powerMap S line id f x
  have hp : S.param line k y = x := S.param_powerMap S line id f x
  refine ⟨y,fun i => ?_,hp⟩
  rw [hp,show S.slot line k i y = f i x from S.slot_powerMap S line id f i x]
  exact (he i).symm

theorem finite_modularLift (x : S.X) : (modularLifts U ∩ S.param line k ⁻¹' {x}).Finite := by
  let T := modularLifts U ∩ S.param line k ⁻¹' {x}
  let f := values (S.slot line k)
  have hi : InjOn f T := by
    intro y hy z hz h
    exact S.power_ext line (hy.2.trans hz.2.symm) fun i => coord_injective (congrFun h i)
  apply Set.Finite.of_finite_image _ hi
  refine (Set.Finite.pi' (fun i => finite_jInvariant_fiber ((U i).jValue x))).subset ?_
  rintro _ ⟨y,hy,rfl⟩ i
  let P := PeriodSquare.parameter (S.slot_regular line k i)
  exact ⟨P.nonzero y,P.ne_one y,(hy.1 i).symm.trans (congrArg (U i).jValue hy.2)⟩

end
end ZilberPink.Legendre.Factors
