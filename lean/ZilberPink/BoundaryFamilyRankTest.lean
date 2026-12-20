import ZilberPink.BoundaryFamilyRankFrame
import ZilberPink.BoundaryFamilyRankReduce
import ZilberPink.BoundaryFamilyGlobal

/-! Arithmetic rank persistence and uniform positivity along an
analytic parameterization of the rational-return locus. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Filter Set Matrix Coordinates PlaneVariation PlaneFlag HodgeMinors BoundaryPositivity PathCover
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r n h : ℕ} {v : Vec h} {C : Specialization.Chart v n}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : E} {f : E → Vec n}
  {H : Data E r} {g : E → ℂ → ℂ} {F : E × ℂ → Mat r} {T : ℂ × E → Mat r}
  {P : Finset ℂ} {V : Variation (AffineLine.model P) r} {p : Pole P}
  (J : V.EndBasis (line P) p) (R : Realization V (H.coeff s))

theorem ArithmeticEnd.exists_test (D : ArithmeticEnd C f H s g V.label F)
    (hf : AnalyticAt ℂ f s) (h₀ : f s = 0) (hg : g s = axis p) (hT : H.Link s g T) :
    ∃ Q : EndTest J R g T F, ∀ᶠ y in 𝓝 s, Q.Ranks y := by
  obtain ⟨N,B,A,δ,c,hN,hB,hA,hd,hc,hi,hs⟩ := D.ramified J R hg hT
  have hb : (B 0).det ≠ 0 := by
    obtain ⟨z,hz⟩ := (nearby_slices hs).self_of_nhds.exists
    intro h
    have ht := hz.1
    rw [h₀,evaluate_det,h,Polynomial.eval_zero] at ht
    exact ht rfl
  obtain ⟨L,hL,hl,he⟩ := hB.adapt V.label hb
  let K := fun t : ℂ × E => evaluate (L (f t.2)) (δ*t.1)
  have hk : AnalyticAt ℂ K (0,s) := by
    have ht : AnalyticAt ℂ (fun t : ℂ × E => (δ*t.1,f t.2)) (0,s) :=
      (analyticAt_const.fun_mul analyticAt_fst).prod (hf.comp_of_eq analyticAt_snd rfl)
    exact (hL.analytic 0).comp_of_eq ht (by simp [h₀])
  have hu : Tendsto f (𝓝 s) (𝓝 0) := h₀ ▸ hf.continuousAt.tendsto
  have ht : ∀ᶠ t in 𝓝 ((0:ℂ),s), t.1 ≠ 0 → ∀ i, step V.label (A t * K t) i = step V.label (cyclicFrame J R g T F t) i := by
    filter_upwards [hs,(continuous_snd.tendsto ((0:ℂ),s)).eventually (hu.eventually he)] with t hs he hn i
    have he' := he (δ*t.1) (mul_ne_zero hd hn) (hs hn).1
    exact (mul_steps (A t) he' i).symm.trans ((hs hn).2 i)
  let Q : EndTest J R g T F := ⟨N ∘ f,K,A,c,hc,hk,by simpa [K,h₀] using hl,hA,hi,ht⟩
  refine ⟨Q,?_⟩
  filter_upwards [hu.eventually (stratum_regular V.label hN hL.regular)] with y hy
  simpa only [EndTest.Ranks,Q,K,Function.comp_apply,h₀,mul_zero] using hy

variable {R} {U : Motion H s P} {x : punctured P}

theorem Center.arithmetic_polar (h : Center H s F x R) (hr : H.Regular s)
    (hf : AnalyticAt ℂ f s) (h₀ : f s = 0)
    (hF : ∀ z ∈ H.D s, ContinuousAt F (s,z))
    (ha : ∀ᶠ y in 𝓝 s, H.Admissible V.weight V.label (form V x) F y ∧ H.Basis F y)
    (he : ∀ p, Nonempty (ArithmeticEnd C f H s (U.chart p) V.label F)) :
    ∀ᶠ y in 𝓝 s, ∀ z, H.Polar V.weight V.label (form V x) F y z := by
  haveI := h.pathConnected
  let J := V.endBasis (line_curve P)
  obtain ⟨T,hT⟩ := U.exists_links hr (ha.mono fun _ h => h.1.1)
  choose Q hQ using fun p => (Classical.choice (he p)).exists_test (J p) R hf h₀ (U.center p) (hT p)
  let D : TestedEnds R U F := ⟨J,T,hT,Q⟩
  filter_upwards [D.global_polar h hr hF ha.self_of_nhds.2,ha,eventually_all.mpr hQ] with y hh ha hr
  exact hh ha.1 ha.2 hr

end
end ZilberPink.Fuchsian.BoundaryFamily
