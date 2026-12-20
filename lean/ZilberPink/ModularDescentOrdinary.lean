import ZilberPink.ModularDescentScalar
import ZilberPink.CMSeparateParameters
import ZilberPink.AlgebraicScalarDensity
import ZilberPink.YPBasis

/-!
# Algebraic ordinary centers for the modular function
-/

namespace ZilberPink.Legendre.ModularDescent

open Filter Set Coordinates AffineLine PlaneVariation PathCover
open scoped Topology
noncomputable section

theorem analytic_invariant {x : ℂ} (hx : x ∉ twice) : AnalyticAt ℂ jInvariant x := by
  have hh : x ≠ 0 ∧ x ≠ 1 := by simpa [twice] using hx
  have ht : x^2*(1-x)^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hh.1) (pow_ne_zero _ (sub_ne_zero.mpr hh.2.symm))
  unfold jInvariant
  fun_prop

theorem algebraic_preimage {x : ℂ} (hx : x ∉ twice) (he : ∀ σ : ArithmeticAut, σ (jInvariant x) = jInvariant x) :
    IsAlgebraic ℚ x := by
  have hh : x ≠ 0 ∧ x ≠ 1 := by simpa [twice] using hx
  apply algebraic_of_countable_orbit
  apply (finite_jInvariant_fiber (jInvariant x)).countable.mono
  rintro _ ⟨σ,rfl⟩
  refine ⟨(map_ne_zero σ).mpr hh.1,by simpa using σ.injective.ne hh.2,?_⟩
  simpa only [jInvariant,map_div₀,map_mul,map_pow,map_ofNat,map_add,map_sub,map_one] using he σ

variable {P : Finset ℂ} (U : UpperCharts (model P))

theorem analytic_modularFunction : AnalyticOnNhd ℂ (modularFunction U) (punctured P) := by
  intro z hz
  obtain ⟨A,i,g,hg,hi,_,he⟩ := line_parameter U hz
  have hn : g z ∉ twice := by simpa [twice] using avoids hi
  exact ((analytic_invariant hn).comp hg).congr (he.mono fun _ h => h.2.symm)

theorem exists_ordinary (hn : ¬ ∃ c, ∀ x, U.jValue x = c) :
    ∃ x : punctured P, IsAlgebraic ℚ x.val ∧ deriv (modularFunction U) x.val ≠ 0 := by
  have ha := analytic_modularFunction U
  obtain ⟨z,hz,hd⟩ : ∃ z ∈ punctured P, deriv (modularFunction U) z ≠ 0 := by
    by_contra! he
    letI := pathConnected_punctured P
    have hc : IsPreconnected (punctured P) := isPreconnected_iff_preconnectedSpace.mpr inferInstance
    obtain ⟨u⟩ := (inferInstance : Nonempty (Space P))
    apply hn
    refine ⟨U.jValue u,fun x => ?_⟩
    have h := (isOpen_punctured P).is_const_of_deriv_eq_zero hc ha.differentiableOn he (coord_notMem x) (coord_notMem u)
    simpa only [modularFunction,Function.comp_apply,line_coord] using h
  obtain ⟨x,⟨hx,hd'⟩,hh⟩ := Specialization.algebraic_near z
    (((isOpen_punctured P).eventually_mem hz).and ((ha z hz).deriv.continuousAt.eventually_ne hd))
  exact ⟨⟨x,hx⟩,hh,hd'⟩

end
end ZilberPink.Legendre.ModularDescent
