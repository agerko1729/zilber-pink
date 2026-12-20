import ZilberPink.ModularDescentBranch
import ZilberPink.LegendreGraphJet
import ZilberPink.LegendreAutVelocity
import ZilberPink.LineJetRational

/-!
# A normalized Legendre matrix with arithmetic Taylor expansion
-/

namespace ZilberPink.Legendre.ModularDescent

open Filter Set Coordinates Fuchsian OrbitDescent.Jet PlaneGraph Matrix FilteredLine.LineJet
open scoped Topology MatrixGroups
noncomputable section

variable {P : Finset ℂ} (U : UpperCharts (AffineLine.model P)) {x : ℂ}

def normalized (f : ℂ → ℂ) : ℂ → Mat 2 := along (frame (f 0) (f 0))⁻¹ f

theorem initial {f : ℂ → ℂ} (hf : f 0 ∉ twice) : normalized f 0 = 1 :=
  nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_frame hf))

theorem normalized_pair {f : ℂ → ℂ} (hf : f 0 ∉ twice) (σ : ArithmeticAut)
    (h : ConjugateODE σ.toRingEquiv (PlaneGraph.point x f) (PlaneGraph.point x f)) (i j : Fin 2) :
    GermPair σ (fun t => normalized f t i j) (fun t => normalized f t i j) := by
  let T := (frame (f 0) (f 0))⁻¹
  have he : partner σ T f f = T := by
    rw [partner,show along T f 0 = 1 from initial hf,map_one,one_mul]
  have hp : RationalPair σ.toRingEquiv (PlaneGraph.point x f) (PlaneGraph.point x f) f f := RationalPair.coord 1
  have hg := along_pair h hp hf hf T i j
  rwa [he] at hg

theorem normalized_speed {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hn : f 0 ∉ twice) :
    deriv (fun t => normalized f t 1 0) 0 = deriv f 0 := by
  have h := (along_first (frame (f 0) (f 0))⁻¹ hf hn 1).self_of_nhds.deriv
  change _ = deriv f 0 * normalized f 0 1 1 at h
  rw [initial hn,one_apply_eq,mul_one] at h
  exact h

theorem exists_normalized (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hn : ¬ ∃ c, ∀ x, U.jValue x = c)
    (hx : x ∉ P) (ha : IsAlgebraic ℚ x) (hd : deriv (modularFunction U) x ≠ 0) :
    ∃ (T : SL(2,ℤ)) (f : ℂ → ℂ), f 0 ∉ twice ∧ deriv (fun t => normalized f t 1 0) 0 ≠ 0 ∧
      (∀ σ i j, GermPair σ (fun t => normalized f t i j) (fun t => normalized f t i j)) ∧
      ∀ᶠ t in 𝓝 0, CM.frac T (U.value (PlaneVariation.line P x) (PlaneVariation.line P (x+t))) =
        (Patch.pick (f 0)).value (f t) := by
  obtain ⟨T,i,g,hg,hi,hi',he⟩ := line_parameter U hx
  have hz : g x ∉ twice := by simpa [twice] using avoids hi
  have hc := ((analytic_invariant hz).differentiableAt.hasDerivAt.comp x hg.differentiableAt.hasDerivAt).deriv
  have hh : modularFunction U =ᶠ[𝓝 x] jInvariant ∘ g := he.mono fun _ h => h.2
  rw [hh.deriv_eq,hc] at hd
  obtain ⟨hv,hw⟩ := mul_ne_zero_iff.mp hd
  let f := fun t => g (x+t)
  have hf₀ : f 0 = g x := congrArg g (add_zero x)
  have hff : f 0 ∉ twice := hf₀.symm ▸ hz
  have hf : AnalyticAt ℂ f 0 := hg.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero x)
  have hs : deriv f 0 ≠ 0 := by
    have h := ((show HasDerivAt g (deriv g x) (x+0) by rw [add_zero];exact hg.differentiableAt.hasDerivAt).comp 0
      ((hasDerivAt_id' 0).const_add x)).deriv
    change deriv f 0 = _ at h
    rwa [h,mul_one]
  refine ⟨T,f,hff,by rwa [normalized_speed hf hff],?_,?_⟩
  · obtain ⟨n,p,hp',hp''⟩ := arithmetic_j U hp hn
    let q := polePolynomial P ^ n
    have hq (t) : q.eval t = Fuchsian.poles P t ^ n := by rw [show q = _ from rfl,Polynomial.eval_pow,eval_polePolynomial]
    have hq' : ∀ k, IsAlgebraic ℚ (q.coeff k) := by
      refine algebraic_coefficients_of_equivariant hp fun σ t _ => ?_
      rw [hq,hq,map_pow,arithmetic_poles hp]
    have hq'' (t) (h : t ∉ P) : q.eval t ≠ 0 := by rw [hq];exact pow_ne_zero _ ((poles_ne_zero _ _).mpr h)
    have hrel : ∀ᶠ t in 𝓝 0, p.eval (x+t) = q.eval (x+t) * jInvariant (f t) := by
      filter_upwards [(FilteredLine.LineJet.translate x).eventually he,(FilteredLine.LineJet.translate x).eventually ((PathCover.isOpen_punctured P).eventually_mem hx)] with t h h'
      unfold f
      rw [← h.2,hp'' _ h',← hq,mul_div_cancel₀ _ (hq'' _ h')]
    exact fun σ => normalized_pair hff σ (branch_ode hp' hq' ha hf hff (hq'' _ hx) (hf₀.symm ▸ hv) hrel σ)
  rw [hf₀,← hi']
  exact ((FilteredLine.LineJet.translate x).eventually he).mono fun _ h => h.1

end
end ZilberPink.Legendre.ModularDescent
