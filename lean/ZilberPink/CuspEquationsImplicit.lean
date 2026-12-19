import ZilberPink.RegularGerm

/-! # Local analytic recovery when the vertical derivative is injective -/

namespace ZilberPink.ComplexGerms

open Filter Module
open scoped Topology

variable {E V F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

theorem vertical_recovery {g : E × V → F} {x : E} {b : V} (hg : AnalyticAt ℂ g (x,b))
    (hd : ∀ z, HasDerivAt (fun t : ℂ => g (x,b+t • z)) 0 0 → z = 0) :
    ∃ u : E → V, AnalyticAt ℂ u x ∧ u x = b ∧ ∀ᶠ y in 𝓝 (x,b), g y = g (x,b) → u y.1 = y.2 := by
  let D := fderiv ℂ g (x,b)
  let T := (ContinuousLinearMap.fst ℂ E V).prod D
  have hi : T.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨a,c⟩ he
    have h₁ : a = 0 := congrArg Prod.fst he
    have h₂ : D (a,c) = 0 := congrArg Prod.snd he
    subst a
    have h₃ : c = 0 := by
      apply hd c
      have hh : HasDerivAt (fun t : ℂ => (x,b+t • c)) (0,c) 0 := by
        simpa only [one_smul] using (hasDerivAt_const (0:ℂ) x).prodMk (((hasDerivAt_id (0:ℂ)).smul_const c).const_add b)
      have hu : HasFDerivAt g D (x,b) := hg.differentiableAt.hasFDerivAt
      simpa only [h₂,Function.comp_def] using hu.comp_hasDerivAt_of_eq 0 hh (by simp)
    rw [h₃]
    rfl
  letI := FiniteDimensional.complete ℂ (E × V)
  let A := LinearMap.toContinuousLinearMap T.toLinearMap.leftInverse
  let J := fun y => A (y.1, g y)
  let e := ContinuousLinearEquiv.refl ℂ (E × V)
  have he : A.comp T = e.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun v => LinearMap.leftInverse_apply_of_inj hi v
  have hJ : AnalyticAt ℂ J (x,b) := (A.analyticAt _).comp (analyticAt_fst.prod hg)
  have hh : HasStrictFDerivAt J e.toContinuousLinearMap (x,b) := by
    rw [← he]
    exact A.hasStrictFDerivAt.comp _ ((ContinuousLinearMap.fst ℂ E V).hasStrictFDerivAt.prodMk hg.hasStrictFDerivAt)
  let L := hh.localInverse J e (x,b)
  have hL : AnalyticAt ℂ L (J (x,b)) :=
    (hh.toOpenPartialHomeomorph J).analyticAt_symm' hh.mem_toOpenPartialHomeomorph_source hJ hh.hasFDerivAt.fderiv
  let a := fun y : E => A (y,g (x,b))
  have ha : AnalyticAt ℂ a x := (A.analyticAt _).comp (analyticAt_id.prod analyticAt_const)
  refine ⟨Prod.snd ∘ L ∘ a,analyticAt_snd.comp (hL.comp_of_eq ha rfl),congrArg Prod.snd hh.localInverse_apply_image,?_⟩
  filter_upwards [hh.eventually_left_inverse] with y hy he
  change (L (A (y.1,g (x,b)))).2 = y.2
  rw [← he]
  exact congrArg Prod.snd hy

end ZilberPink.ComplexGerms
