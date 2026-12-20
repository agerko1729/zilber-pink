import ZilberPink.NeatTranslateInjective

/-!
# Analytic recovery of a coordinate at level four
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace NeatMarker

theorem diff {x : ℂ} (hx : x ∈ valid) :
    AnalyticAt ℂ lam x ∧ deriv lam x = 4*extra x x / (den x * den x) := by
  have hd := pow_ne_zero 2 (denominator_ne hx.1)
  constructor
  · exact (analyticAt_const.mul (analyticAt_id.pow 2)).div ((analyticAt_const.add (analyticAt_id.pow 2)).pow 2) hd
  have h := (hasDerivAt_id' x).pow 2
  have hh := ((hasDerivAt_const x (4 : ℂ)).mul h).div (((hasDerivAt_const x (1 : ℂ)).add h).pow 2) hd
  rw [show deriv lam x = _ from hh.deriv]
  dsimp [extra,den]
  ring

theorem unramified {x : ℂ} (hx : x ∈ valid) (hi : obstruction x x ≠ 0) :
    AnalyticAt ℂ J x ∧ deriv J x ≠ 0 := by
  obtain ⟨hd,hf⟩ := good_of_ne hx hx hi
  obtain ⟨ha,he⟩ := Translates.diff hx.1 hx.2
  obtain ⟨hb,hk⟩ := diff hx
  refine ⟨ha.comp hb,?_⟩
  rw [show deriv J x = _ from (ha.differentiableAt.hasDerivAt.comp x hb.differentiableAt.hasDerivAt).deriv,he,hk]
  have hv := pow_ne_zero 2 (denominator_ne hx.1)
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) hf) (pow_ne_zero _ (mul_ne_zero
    (pow_ne_zero _ hx.1) (pow_ne_zero _ (sub_ne_zero.mpr hx.2.symm)))))
    (div_ne_zero (mul_ne_zero (by norm_num) hd) (mul_ne_zero hv hv))

theorem inverse {v : Fin 44 → ℂ} (hi : Injective v) {x : ℂ} (hx : ∀ i, x+v i ∈ valid) :
    ∃ (i : Fin 44) (b : ℂ → ℂ), AnalyticAt ℂ b (J (x+v i)) ∧ ∀ᶠ u in 𝓝 x, b (J (u+v i)) = u := by
  obtain ⟨i,hh⟩ := obstruction_ne hi x x
  obtain ⟨ha,hd⟩ := unramified (hx i) hh
  obtain ⟨g,hg,hu⟩ : ∃ g : ℂ → ℂ, AnalyticAt ℂ g (J (x+v i)) ∧
      ∀ᶠ t in 𝓝 (x+v i), g (J t) = t :=
    ⟨_,ha.analyticAt_localInverse hd,ha.hasStrictDerivAt.eventually_left_inverse hd⟩
  refine ⟨i,fun t => g t-v i,hg.sub analyticAt_const,?_⟩
  have ht : Continuous (fun u : ℂ => u+v i) := continuous_id.add continuous_const
  filter_upwards [(ht.tendsto x).eventually hu] with u hu
  exact (congrArg (fun t : ℂ => t-v i) hu).trans (add_sub_cancel_right _ _)

end NeatMarker
end
end ZilberPink.Legendre
