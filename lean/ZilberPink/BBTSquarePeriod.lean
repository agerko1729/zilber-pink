import ZilberPink.BBTSquareCharts
import ZilberPink.PeriodReachDimension

/-!
# The period image and its singularities in the j-plane
-/

namespace ZilberPink.Legendre.ModularSquare

open Coordinates WeightedVariation DomainQuotient Set Function
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (A B : Legendre.Parameter M)

def values (x : X) : Vec 2 := ![jInvariant (A.f x),jInvariant (B.f x)]

variable [IrreducibleSpace X] (hs : M.Smooth) (ha : (system A B).data.a (whole X) = 2) (z : X)

include ha in
theorem period (x : X) :
    invariant ((system A B).hodgePeriodMap (monodromy_le_level A B z) hs (M.point x)) = values A B x := by
  let V := system A B
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let C : V.hodgeDomain z := ⟨_,V.transportedFrame_mem_hodgeDomain hs γ⟩
  have h (U : Legendre.Parameter M) (F : (A.weighted.plus B.weighted).MarkedProjection U.weighted) :
      Modular.projectedJ F.P label C.val.val = jInvariant (U.f x) := by
    let D : U.variation.hodgeDomain z := ⟨_,U.variation.transportedFrame_mem_hodgeDomain hs γ⟩
    have hh : Modular.Displays F.P label C.val.val D.val := by
      have hh := F.project_mul (F.respects_transport γ) (F.projects x) 1
      rw [F.l_transport] at hh
      exact hh
    exact hh.projectedJ.trans (U.frameJ_transport γ)
  refine (invariant_project (fullDomain A B hs ha z) C).trans ?_
  funext i
  fin_cases i
  · exact h A (MarkedProjection.fst A.weighted B.weighted)
  · exact h B (MarkedProjection.snd A.weighted B.weighted)

include hs ha in
theorem image_eq :
    invariant '' (system A B).domainPeriodImage (monodromy_le_level A B z) ((system A B).hodgeDomain z) (whole X) =
      range (values A B) := by
  rw [(system A B).hodgePeriodImage_eq _ hs]
  ext u
  constructor
  · rintro ⟨_,⟨y,_,rfl⟩,rfl⟩
    exact ⟨M.value y,(period A B hs ha z (M.value y)).symm⟩
  rintro ⟨x,rfl⟩
  exact ⟨_,⟨M.point x,mem_univ _,rfl⟩,period A B hs ha z x⟩

include hs ha in
theorem singular_iff (x : X) :
    (system A B).chosenPeriodMap (monodromy_le_level A B z) x ∈
      (system A B).hodgeSingular (monodromy_le_level A B z) ↔
    ¬ ComplexGerms.RegularAt (closure (range (values A B))) (values A B x) ((system A B).data.p (whole X)).toNat := by
  let V := system A B
  let hg := monodromy_le_level A B z
  let D := V.hodgeDomain z
  let Y := V.domainPeriodImage hg D (whole X)
  have hD := fullDomain A B hs ha z
  have hy : V.hodgePeriodMap hg hs (M.point x) ∈ closure Y := by
    unfold Y D
    rw [V.hodgePeriodImage_eq hg hs]
    exact subset_closure ⟨M.point x,mem_univ _,rfl⟩
  have hh : invariant '' closure Y = closure (range (values A B)) :=
    ((jPlane hD).image_closure Y).trans (congrArg closure (image_eq A B hs ha z))
  exact (V.irregular_iff_singular hs hg (arithmetic_level A B hs z ha).domain x).symm.trans
    (not_congr ((regular_iff hD hy _).trans (iff_of_eq (congrArg₂
      (fun T u => ComplexGerms.RegularAt T u (V.data.p (whole X)).toNat) hh (period A B hs ha z x)))))

end
end ZilberPink.Legendre.ModularSquare
