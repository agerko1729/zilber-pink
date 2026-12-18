import ZilberPink.ImmersedDerivative
import ZilberPink.LeviBarrier
import ZilberPink.RegularSheet

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Module Set

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {Y : Subvariety X} {x : X}

/-- If the joint fiber of two maps is isolated on the closure of
a regular sheet, the rank of the first map plus the number of
components of the second bounds the dimension of the sheet.
The rank can be tested on an immersed plot arbitrarily near x. -/
theorem RegularSheet.exists_full_rank (A : RegularSheet M Y x) (L : M.LocalPlot univ x d)
    {k l : ℕ} {F : X → Vec k} {Q : X → Vec l}
    (hf : M.GermAnalytic F x) (hq : M.GermAnalytic Q x)
    (hi : M.Near x (fun y => M.point y ∈ closure A.S → F y = F x → Q y = Q x → y = x))
    {P : X → Prop} (hn : M.Near x P) :
    ∃ (y : X) (B : M.ImmersedPlot Y y (Order.height Y).toNat),
      P y ∧ (Order.height Y).toNat ≤ finrank ℂ (fderiv ℂ (F ∘ B.g) 0).toLinearMap.range + l := by
  let E := (finBasis ℂ (Vec k × Vec l)).equivFun.toContinuousLinearEquiv
  let R := fun y => E ((F y, Q y) - (F x, Q x))
  have hR : M.GermAnalytic R x := by
    apply (GermAnalytic.prod L hf hq).comp (a := fun t => E (t - (F x, Q x)))
    exact (E.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.fun_sub analyticAt_const)
  have h₀ : R x = 0 := by simp [R]
  have hiso : M.Near x (fun y => M.point y ∈ closure A.S → R y = 0 → y = x) := by
    refine hi.mono fun y hy hs he => ?_
    have eq : (F y, Q y) = (F x, Q x) := sub_eq_zero.mp (E.map_eq_zero_iff.mp he)
    exact hy hs (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  obtain ⟨y, B, j, g, ε, ⟨hy, hfy, hqy⟩, hj, hry, hg, hg₀, he, hm⟩ :=
    A.exists_regular_max L hR h₀ hiso (hn.and (hf.near.and hq.near))
  have hinj : Function.Injective (fderiv ℂ (R ∘ B.g) 0) :=
    injective_of_leviMax ((B.center.symm ▸ hry).plot B.plot) (B.plot.analytic_chart (B.center.symm ▸ hj))
      ((B.center.symm ▸ hg).plot B.plot) (B.injective_chart hj)
      (by simpa only [Function.comp_apply, B.center] using hg₀) he hm
  let D := fderiv ℂ (F ∘ B.g) 0
  let C := fderiv ℂ (Q ∘ B.g) 0
  have hD := ((B.center.symm ▸ hfy).plot B.plot).differentiableAt.hasFDerivAt
  have hC := ((B.center.symm ▸ hqy).plot B.plot).differentiableAt.hasFDerivAt
  have hdiff : fderiv ℂ (R ∘ B.g) 0 = E.toContinuousLinearMap.comp (D.prod C) :=
    (E.toContinuousLinearMap.hasFDerivAt.comp 0 ((hD.prodMk hC).sub_const (F x, Q x))).fderiv
  let T := D.toLinearMap.rangeRestrict.prod C.toLinearMap
  have ht : Function.Injective T := by
    intro v w hv
    apply hinj
    rw [hdiff]
    exact congrArg (fun z : D.toLinearMap.range × Vec l => E (z.1.val, z.2)) hv
  refine ⟨y, B, hy, ?_⟩
  simpa only [finrank_prod, Vec, finrank_pi, Fintype.card_fin] using LinearMap.finrank_le_finrank_of_injective ht

end ZilberPink.Coordinates.ProjectiveModel
