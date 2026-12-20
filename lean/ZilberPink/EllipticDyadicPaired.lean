import ZilberPink.EllipticDyadicRealizes
import ZilberPink.EllipticDyadicChart

/-! At an ordinary algebraic modular value, the Legendre equation and the original system realize the same row. -/

namespace ZilberPink.EllipticDyadic

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover Coordinates Fuchsian PlaneVariation AffineLine Legendre Legendre.ModularDescent
open FilteredLine.LineJet Matrix Fuchsian.EllipticMotion
open scoped MatrixGroups Matrix.Norms.Frobenius

variable {P : Finset ℂ} {U : UpperCharts (model P)} {A B : ℂ → Mat 2}
  {x u : ℂ} {J f : ℂ → ℂ}

theorem Branch.right (H : Branch u f) : ∀ᶠ t in 𝓝 (f 0), f (jInvariant t - u) = t := by
  have he : jInvariant (f 0) = u := H.inverse.self_of_nhds.trans (add_zero _)
  have ha := analytic_invariant H.off
  have hl := ha.hasStrictDerivAt.eventually_left_inverse H.speed
  have ht := ha.continuousAt.tendsto.sub (tendsto_const_nhds (x:=u))
  rw [he,sub_self] at ht
  filter_upwards [ht.eventually H.inverse,hl,(H.regular.continuousAt.tendsto.comp ht).eventually hl]
    with t h h₁ h₂
  rw [add_sub_cancel] at h
  exact h₂.symm.trans ((congrArg _ h).trans h₁)

theorem Branch.usual_realizes (H : Branch u f) {C : Realization usual.variation B}
    (h : FlatForm.Adapted C (fun _ => 1)) (he : J =ᶠ[𝓝 (f 0)] jInvariant) :
    Realizes B J (f 0) (vector (slope f u)) := by
  have hv := he.self_of_nhds.trans (H.inverse.self_of_nhds.trans (add_zero _))
  apply H.realizes (U:=usual.charts) h H.off ((analytic_invariant H.off).congr he.symm).continuousAt hv (T:=1)
  filter_upwards [he,H.right,(isOpen_punctured twice).eventually_mem H.off] with t ht hr hk
  rw [ht,hr,usual_value H.off hk]
  simp [CM.frac,CM.row]

theorem paired {C : Realization U.variation A} {T : Realization usual.variation B}
    (h : FlatForm.Adapted C (fun _ => 1)) (h' : FlatForm.Adapted T (fun _ => 1))
    (D : Chart P) (E : Chart twice)
    (hD : ∀ t ∉ P, modularFunction U t = D.J.val t) (hE : ∀ t ∉ twice, E.J.val t = jInvariant t)
    (hx : x ∉ P) (ha : IsAlgebraic ℚ x) (hd : deriv D.J.val x ≠ 0) :
    ∃ y ∉ twice, IsAlgebraic ℚ y ∧ E.J.val y = D.J.val x ∧
      ∃ b : ℂ → ℂ, ContinuousAt b (D.J.val x) ∧ b (D.J.val x) = 0 ∧
        (∃ᶠ t in 𝓝 (D.J.val x), b t ≠ 0) ∧ Realizes A D.J.val x (vector b) ∧ Realizes B E.J.val y (vector b) := by
  have he : modularFunction U =ᶠ[𝓝 x] D.J.val := ((isOpen_punctured P).eventually_mem hx).mono hD
  obtain ⟨S,f,hf,h₀,hv,hs,hi,hm⟩ := Legendre.EllipticMotion.parameter_at_value U hx (he.deriv_eq.symm ▸ hd)
  rw [he.self_of_nhds] at hi hm
  have H : Branch (D.J.val x) f := ⟨D.arithmetic_value ha,hf,h₀,hv,hs,hi⟩
  have hj := (hE _ h₀).trans (hi.self_of_nhds.trans (add_zero _))
  refine ⟨f 0,h₀,E.algebraic_level H.value ⟨h₀,hj⟩,hj,slope f _,H.analytic.continuousAt,H.zero,H.moving,
    H.realizes h hx (D.J.analytic hx).continuousAt rfl (T:=S) ?_,
    H.usual_realizes h' (((isOpen_punctured twice).eventually_mem h₀).mono hE)⟩
  filter_upwards [he,hm] with t ht hh
  rwa [ht] at hh

end
end ZilberPink.EllipticDyadic
