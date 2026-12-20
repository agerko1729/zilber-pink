import ZilberPink.ModularDescentContinue

/-! Equality of projective row germs and its behavior under a local analytic coordinate. -/

namespace ZilberPink.ProjectiveBranches

open Set Function Matrix Coordinates Filter unitInterval
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

abbrev Row := ℂ → Vec 2

def Agrees (u : ℂ) (f g : Row) : Prop := ∀ᶠ z in 𝓝 u, f z 0 * g z 1 = f z 1 * g z 0

namespace Agrees

variable {u : ℂ} {f g h : Row}

theorem refl (u : ℂ) (f : Row) : Agrees u f f := .of_forall fun _ => mul_comm _ _

theorem of_eq (he : f =ᶠ[𝓝 u] g) : Agrees u f g :=
  he.mono fun _ e => by rw [e,mul_comm]

theorem symm (he : Agrees u f g) : Agrees u g f :=
  he.mono fun _ e => by rw [mul_comm,←e,mul_comm]

theorem trans (he : Agrees u f g) (he' : Agrees u g h)
    (hg : ContinuousAt g u) (hn : g u ≠ 0) : Agrees u f h := by
  filter_upwards [he,he',hg.eventually_ne hn] with z a b c
  by_cases h₀ : g z 0 = 0
  · have h₁ : g z 1 ≠ 0 := by
      intro hh
      apply c
      ext i
      fin_cases i
      · exact h₀
      exact hh
    apply mul_left_cancel₀ h₁
    linear_combination h z 1 * a + f z 1 * b
  apply mul_left_cancel₀ h₀
  linear_combination h z 0 * a + f z 0 * b

theorem propagate {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (he : Agrees u f g) (hu : u ∈ U) {v : ℂ} (hv : v ∈ U) : Agrees v f g := by
  have hh (i j : Fin 2) : AnalyticOnNhd ℂ (fun z => f z i * g z j) U := fun z hz =>
    (analyticAt_pi_iff.mp (hf z hz) i).mul (analyticAt_pi_iff.mp (hg z hz) j)
  exact (ho.eventually_mem hv).mono fun _ hz =>
    (hh 0 1).eqOn_of_preconnected_of_eventuallyEq (hh 1 0) hc hu he hz

theorem comp {J : ℂ → ℂ} (he : Agrees (J u) f g) (hj : ContinuousAt J u) :
    Agrees u (f ∘ J) (g ∘ J) := hj.eventually he

theorem of_comp {J : ℂ → ℂ} (he : Agrees u (f ∘ J) (g ∘ J))
    (hj : AnalyticAt ℂ J u) (hd : deriv J u ≠ 0) : Agrees (J u) f g := by
  have hk := hj.analyticAt_localInverse hd
  have h₀ := (hj.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
  have ht := hk.continuousAt.tendsto
  rw [h₀] at ht
  filter_upwards [ht.eventually he,hj.hasStrictDerivAt.eventually_right_inverse hd] with z h e
  simpa only [Function.comp_apply,e] using h

theorem mul_right (he : Agrees u f g) (M : Mat 2) :
    Agrees u (fun z j => ∑ i, f z i * M i j) (fun z j => ∑ i, g z i * M i j) := by
  filter_upwards [he] with z h
  simp only [Fin.sum_univ_two]
  linear_combination (M 0 0 * M 1 1 - M 0 1 * M 1 0) * h

end Agrees

end
end ZilberPink.ProjectiveBranches
