import ZilberPink.TranslatedInvariants
import ZilberPink.ArcParameter

/-!
# At least one of ten translates has a holomorphic local inverse
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
namespace Translates

theorem diff {x : ℂ} (hx : x ≠ 0) (hx' : x ≠ 1) :
    AnalyticAt ℂ jInvariant x ∧ deriv jInvariant x = 256 * off x x / (x^2*(1-x)^2)^2 := by
  have hd : x^2*(1-x)^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ (sub_ne_zero.mpr hx'.symm))
  constructor
  · exact (analyticAt_const.mul (((analyticAt_const.sub analyticAt_id).add (analyticAt_id.pow 2)).pow 3)).div
      ((analyticAt_id.pow 2).mul ((analyticAt_const.sub analyticAt_id).pow 2)) hd
  have h := hasDerivAt_id' x
  have k := (hasDerivAt_const x (1 : ℂ)).sub h
  have hd' := ((hasDerivAt_const x (256 : ℂ)).mul ((k.add (h.pow 2)).pow 3)).div
    ((h.pow 2).mul (k.pow 2)) hd
  rw [show deriv jInvariant x = _ from hd'.deriv]
  dsimp [off]
  ring

theorem inverse {x : ℂ} (hx : x ∈ good) :
    ∃ (i : Fin 10) (b : ℂ → ℂ), AnalyticAt ℂ b (jInvariant (shift x i)) ∧
      ∀ᶠ u in 𝓝 x, b (jInvariant (shift u i)) = u := by
  obtain ⟨i,hi⟩ := off_ne x x
  obtain ⟨ha,he⟩ := diff (hx i).1 (hx i).2
  have hd : deriv jInvariant (shift x i) ≠ 0 := by
    rw [he]
    exact div_ne_zero (mul_ne_zero (by norm_num) hi) (pow_ne_zero _ (mul_ne_zero
      (pow_ne_zero _ (hx i).1) (pow_ne_zero _ (sub_ne_zero.mpr (hx i).2.symm))))
  obtain ⟨g,hg,hu⟩ : ∃ g : ℂ → ℂ, AnalyticAt ℂ g (jInvariant (shift x i)) ∧
      ∀ᶠ t in 𝓝 (shift x i), g (jInvariant t) = t :=
    ⟨_,ha.analyticAt_localInverse hd,ha.hasStrictDerivAt.eventually_left_inverse hd⟩
  refine ⟨i,fun t => g t - (i.val : ℂ),hg.sub analyticAt_const,?_⟩
  have ht : Continuous (fun u => shift u i) := continuous_id.add continuous_const
  filter_upwards [(ht.tendsto x).eventually hu] with u hu
  exact (congrArg (fun v : ℂ => v-(i.val : ℂ)) hu).trans (add_sub_cancel_right _ _)

end Translates
end
end ZilberPink.Legendre
