import ZilberPink.ConjugateBelyiPull

/-!
# Returns in polynomial coordinate changes and their coefficient conjugates
-/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Matrix Coordinates Filter Set PathCover AffineLine Infinitesimal ConjugateReturn
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {A : ℂ → Mat r} {P Q : Finset ℂ} {f : Space P → Space Q}
    (hf : (model P).RegularInCharts (model Q) f)
    {q : Polynomial ℂ} (he : ∀ x, q.eval (coord x) = coord (f x))

private theorem pull_return {D D' : Set ℂ} {g : ℂ → ℂ} {x : D} {y : D'} (γ : Path x x) (δ : Path y y)
    (ha : AnalyticOnNhd ℂ A D') (hg : ∀ z, AnalyticAt ℂ g z) (h : ∀ t, g (γ t).val = (δ t).val) :
    returnMatrix (pull g A) γ 1 = returnMatrix A δ 1 := by
  obtain ⟨u,hu,h₀,_⟩ := (linearTable ha).transport.continuation δ 1
  have hb (t) : AnalyticAt ℂ (pull g A) (γ t).val := by
    have ht := ha _ (δ t).property
    rw [← h t] at ht
    exact (hg _).deriv.fun_smul (ht.comp (hg _))
  have hh : Along (LinearAt (pull g A)) γ u := by
    intro t
    obtain ⟨F,hF,hc⟩ := hu t
    rw [← h t] at hF
    refine ⟨F ∘ g,?_,hc.mono fun k hk => ?_⟩
    · filter_upwards [(hg _).continuousAt.eventually hF] with z hz
      exact (hz.scomp z (hg z).differentiableAt.hasDerivAt).congr_deriv (smul_mul_assoc _ _ _).symm
    rwa [Function.comp_apply,h]
  rw [returnMatrix_eq hb hh h₀,returnMatrix_eq (fun t => ha _ (δ t).property) hu h₀]

include he in
theorem trace_on_image {V : Variation (model Q) r} (C : Realization V A) (hA : LogarithmicEnds Q A)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hq : ∀ t ∈ Q, IsAlgebraic ℚ t)
    (hd : 0 < q.natDegree) (ha : ∀ n, IsAlgebraic ℚ (q.coeff n)) (h : ArithmeticConnection (V.pullback hf))
    (x : Space P) (σ : ArithmeticAut) (g : (model P).Loops x) :
    (conjugateRep (planePoint (f x)) C σ hq hA (planeLoops (f x) (hf.loops x g))).trace =
      (V.piMatrices ((model Q).point (f x)) (hf.loops x g)).trace := by
  let y := planePoint x
  let z := planePoint (f x)
  let D := C.pullLine hf he (fun t _ => (q.hasDerivAt t).differentiableAt)
  have ht := hA.polynomial_pull (P:=P) (fun _ hu => C.analytic_connection hu) hd
  obtain ⟨S,_,hs⟩ := exists_generating_loops P y
  have hk : q.map σ.toRingHom = q := by ext n;rw [Polynomial.coeff_map];exact σ.fix (ha n)
  have hu : V.piMatrices ((model Q).point (f x)) (hf.loops x g) =
      (V.pullback hf).loopMatrices (classicalLine P) y (planeLoops x g) := by
    rw [planeLoops_matrix,V.piMatrices_pullback hf]
    rfl
  rw [hu,conjugateRep,returnRep_trace]
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  subst g
  let a : Path y y := γ.map (classicalLine P).symm.continuous
  let b : Path z z := (hf.onPath γ).map (classicalLine Q).symm.continuous
  have hv (t) : q.eval (a t).val = (b t).val := he ((model P).value (γ t))
  change (returnRep (conjugate_analytic hq C hA σ) z (L:=1) (by simp) (.fromPath (.mk b))).trace =
    ((V.pullback hf).loopMatrices (classicalLine P) y (.fromPath (.mk a))).trace
  rw [returnRep_loop,← trace_of_arithmetic hp D ht hs h σ a,conjugate_polynomial_pull σ A hk]
  exact congrArg Matrix.trace (pull_return (g:=q.eval) a b (conjugate_analytic hq C hA σ)
    (fun _ => analyticAt_id.aeval_polynomial q) hv).symm

end
end ZilberPink.Fuchsian.BoundaryFamily
