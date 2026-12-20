import ZilberPink.EllipticModularLifts
import ZilberPink.EllipticModularRanks
import ZilberPink.EllipticModularTransfer
import ZilberPink.AndreParametersOptima

/-!
# Finiteness via the modular correspondence

The bound on orbit dimension is only needed on the irreducible
components of the closed input.
-/

namespace ZilberPink.Legendre.Factors

open Coordinates Set AffineLine
noncomputable section

variable {S : ModelObj} {k r : ℕ} {V : Variation S.M r} (U : Fin k → UpperCharts S.M)

theorem finite_optima_of_modular_ranks
    (hk : ∀ x, V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    {A : Set S.X} (hA : IsClosed A) (ha : ∀ Y ∈ maximalMembers (inside A), V.data.a Y ≤ 2) :
    (optima V.data.e (inside A)).Finite := by
  letI := S.M.noetherian
  let B := modularLifts U ∩ S.param line k ⁻¹' A
  let g := S.param_regular line k
  let P := fun i => PeriodSquare.parameter (S.slot_regular line k i)
  let W := system (fun i => (P i).charts)
  have hP : Parameters W (values (S.slot line k)) := ofParameters P
  have hb : IsClosed B := (isClosed_modularLifts U).inter (hA.preimage g.continuous)
  have he : S.param line k '' B = A := by
    refine Subset.antisymm (image_subset_iff.mpr inter_subset_right) ?_
    intro x hx
    obtain ⟨y,hy,rfl⟩ := exists_modularLift U x
    exact ⟨y,⟨hy,hx⟩,rfl⟩
  have hd : ∀ x, (B ∩ S.param line k ⁻¹' {x}).Finite :=
    fun x => (finite_modularLift U x).subset fun _ h => ⟨h.1.1,h.2⟩
  have hr : ∀ y ∈ B, V.pointOrbitRank (S.param line k y) = W.V.pointOrbitRank y := by
    intro y hy
    let x := S.param line k y
    have hj (i : Fin k) : Delta.J ((U i).value x x) = Delta.J ((P i).charts.value y y) :=
      add_right_cancel ((hy.1 i).trans (Delta.J_patch _ ((P i).charts.covers y)).symm)
    have hh := classes_eq_of_J_eq (fun i => (U i).pos x x ((U i).covers x))
      (fun i => (P i).charts.pos y y ((P i).charts.covers y)) hj
    exact (hk x).trans ((congrArg (fun C : Set (Set (Fin k)) => (C.ncard : ℤ)) hh).trans
      (system_rank _ y).symm)
  apply g.finite_optima_of_correspondence S.smooth hA hb he hd hr
  apply hP.finite_optima_of_components_le_two (S.slot_regular line k) hb
  intro Y hY
  have ht : g.imageClosure Y ∈ inside A :=
    closure_minimal ((image_mono hY.1).trans he.subset) hA
  obtain ⟨Z,hZ,hYZ⟩ := exists_maximal_inside hA ht
  rw [← g.domain_imageClosure_of_ranks S.smooth (fun y hy => hr y (hY.1 hy))]
  exact (V.domain_mono hYZ).trans (ha _ hZ)

theorem finiteOptima_of_modular_ranks
    (hk : ∀ x, V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    (ha : V.data.a (whole S.X) ≤ 2) : V.FiniteOptima :=
  fun _ hA => finite_optima_of_modular_ranks U hk hA fun Y _ => (V.domain_mono (le_whole Y)).trans ha

theorem finiteOptima_upperCharts (ha : (system U).V.data.a (whole S.X) ≤ 2) :
    (system U).V.FiniteOptima :=
  finiteOptima_of_modular_ranks U (system_rank U) ha

end
end ZilberPink.Legendre.Factors
