import ZilberPink.LegendreAutValues
import ZilberPink.LegendreAutMap

/-!
# Arithmetic invariance of the projective de Rham comparison
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open OrbitDescent.Jet
namespace PlaneGraph.MatchCurve

variable (C : MatchCurve)

def graph : PeriodSquare.Graph := ⟨C.x,C.y,C.hx,C.hy,C.analytic⟩

private theorem same_branch (σ : ArithmeticAut) {D : MatchCurve}
    (h : ConjugateODE σ.toRingEquiv C.state D.state) (hr : C.graph.Rational)
    (hx : IsAlgebraic ℚ C.x) : D.y =ᶠ[𝓝 0] C.y := by
  have hp : RationalPair σ.toRingEquiv C.state D.state C.y D.y := RationalPair.coord (I := Index) (.inl 1)
  have hh : GermPair σ C.y C.y :=
    ⟨C.analytic,C.analytic,fun n => σ.fix (C.graph.algebraic_derivatives hr hx n)⟩
  have he := ((hp.germPair h).sub hh).zero_iff.mp (.of_forall fun _ => sub_self _)
  exact he.mono fun _ h => sub_eq_zero.mp h

theorem conjugate_proportional (hr : C.graph.Rational) (hx : IsAlgebraic ℚ C.x) (σ : ArithmeticAut) :
    ∃ c : ℂ, σ.toRingHom.mapMatrix (deRhamMap C.x (C.y 0) C.betti) = c • deRhamMap C.x (C.y 0) C.betti := by
  obtain ⟨D,h₁,_,H⟩ := conjugate_state σ.toRingEquiv C
  have hd : D.x = C.x := h₁.trans (σ.fix hx)
  have hh : D.y =ᶠ[𝓝 0] C.y := C.same_branch σ H hr hx
  let v := (Patch.pick C.x).value
  have hv : AnalyticAt ℂ v C.x := (Patch.pick _).analytic_value (mem_pick C.hx)
  let f := fun t : ℂ => v (C.x+t)
  have hf : AnalyticAt ℂ f 0 := hv.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)
  have hn : ¬ ∀ᶠ t in 𝓝 0, f t = f 0 := by
    intro hn
    have he : v =ᶠ[𝓝 C.x] fun _ => f 0 := (translate C.x).mpr hn
    exact (Patch.pick _).deriv_value_ne (mem_pick C.hx) (he.deriv_eq.trans (deriv_const _ _))
  have he : ∀ᶠ t in 𝓝 0, Matches D.betti (f t) ((Patch.pick (C.y 0)).value (C.y t)) := by
    filter_upwards [D.betti_matches,hh] with t hm ht
    rwa [hd,hh.self_of_nhds,ht] at hm
  obtain ⟨c,hc⟩ := Matches.proportional hf.continuousAt hn C.det_betti C.betti_matches he
  refine ⟨c,?_⟩
  rw [C.conjugate_map H,hd,hh.self_of_nhds,hc]
  simp only [deRhamMap,mul_smul_comm,smul_mul_assoc]

end PlaneGraph.MatchCurve
end
end ZilberPink.Legendre
