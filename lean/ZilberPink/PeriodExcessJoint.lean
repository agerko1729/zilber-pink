import ZilberPink.PeriodExcessRows

/-!
# Injectivity of a map augmented by coordinate functions
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace PeriodExcess
open Module
variable {n d k l : ℕ}

theorem exists_joint {A : Vec d → Vec k} {B : Vec d → Vec n} {t : Vec d}
    (ha : AnalyticAt ℂ A t) (hb : AnalyticAt ℂ B t) (hi : Injective (fderiv ℂ B t))
    (hl : finrank ℂ (fderiv ℂ A t).toLinearMap.range + l = d) :
    ∃ q : Fin l → Fin n, ∃ U ∈ 𝓝 t, InjOn (fun x => (A x, B x ∘ q)) U := by
  let F := fderiv ℂ A t
  let G := fderiv ℂ B t
  have hk : finrank ℂ F.toLinearMap.ker = l := by
    have h := F.toLinearMap.finrank_range_add_finrank_ker
    rw [finrank_pi,Fintype.card_fin] at h
    change finrank ℂ F.toLinearMap.range + l = d at hl
    omega
  subst l
  obtain ⟨q,hq⟩ := complement F G hi
  let D := F.prod ((select q).comp G)
  let π := D.toLinearMap.leftInverse.toContinuousLinearMap
  let u := fun x => (A x, B x ∘ q)
  have he : π.comp D = (ContinuousLinearEquiv.refl ℂ (Vec d)).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun v => LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hq) v
  have hu : HasStrictFDerivAt (π ∘ u) (ContinuousLinearEquiv.refl ℂ (Vec d)).toContinuousLinearMap t := by
    rw [← he]
    exact π.hasStrictFDerivAt.comp t (ha.hasStrictFDerivAt.prodMk ((select q).hasStrictFDerivAt.comp t hb.hasStrictFDerivAt))
  refine ⟨q,_, hu.eventually_left_inverse,fun x hx y hy h => ?_⟩
  have hh : (π ∘ u) x = (π ∘ u) y := congrArg π h
  exact hx.symm.trans ((congrArg _ hh).trans hy)

end PeriodExcess
end
end ZilberPink.Coordinates
