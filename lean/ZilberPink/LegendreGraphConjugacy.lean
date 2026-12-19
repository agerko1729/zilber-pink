import ZilberPink.LegendreGraphEquation
import ZilberPink.LegendreGermPair

/-!
# Conjugate implicit branches in the affine plane
-/

namespace ZilberPink.Legendre.PlaneGraph

open Filter MvPolynomial Coordinates OrbitDescent.Jet
open scoped Topology
noncomputable section

variable {p : MvPolynomial (Fin 2) ℂ} {x : ℂ} {y : ℂ → ℂ} (σ : ArithmeticAut)

private theorem eval_map_pair (x y : ℂ) (p : MvPolynomial (Fin 2) ℂ) :
    eval ![σ x,σ y] (p.map σ.toRingHom) = σ (eval ![x,y] p) := by
  have he : ![σ x,σ y] = σ.toRingHom ∘ ![x,y] := by ext i; fin_cases i <;> rfl
  rw [he,eval_map,← eval₂_comp]
  rfl

theorem exists_conjugate (hy : AnalyticAt ℂ y 0)
    (he : ∀ᶠ t in 𝓝 0, eval ![x+t,y t] p = 0) (hn : eval ![x,y 0] (pderiv 1 p) ≠ 0) :
    ∃ Y : ℂ → ℂ, AnalyticAt ℂ Y 0 ∧ Y 0 = σ (y 0) ∧
      ConjugateODE σ.toRingEquiv (point x y) (point (σ x) Y) := by
  let P := p.map σ.toRingHom
  have h₀ : eval ![σ x,σ (y 0)] P = 0 := by
    have hz : eval ![x,y 0] p = 0 := by simpa only [add_zero] using he.self_of_nhds
    rw [show P = p.map σ.toRingHom from rfl,eval_map_pair,hz,map_zero]
  have h₁ : eval ![σ x,σ (y 0)] (pderiv 1 P) ≠ 0 := by
    rw [show P = p.map σ.toRingHom from rfl,pderiv_map,eval_map_pair,map_ne_zero]
    exact hn
  obtain ⟨Y,hY,hz,hr⟩ := exists_graph P h₀ h₁
  have hstart : ∀ i, σ.toRingEquiv (point x y 0 i) = point (σ x) Y 0 i := by
    intro i
    fin_cases i
    · simp [point]
    · exact hz.symm
  refine ⟨Y,hY,hz,analyticAt_pi_iff.mp (analytic_point hy),analyticAt_pi_iff.mp (analytic_point hY),hstart,?_⟩
  intro i
  fin_cases i
  · have hd (c t : ℂ) : deriv (fun z : ℂ => c + z) t = 1 := ((hasDerivAt_id t).const_add c).deriv
    exact (RationalPair.const (σ := σ.toRingEquiv) (x := point x y) (y := point (σ x) Y) 1).congr
      (.of_forall fun t => (hd x t).symm) (.of_forall fun t => (map_one _).trans (hd (σ x) t).symm)
  have he' := velocity p hy he hn
  have hr' := velocity P hY hr (hz.symm ▸ h₁)
  have hn' : eval (point x y 0) (pderiv 1 p) ≠ 0 := by simpa [point] using hn
  have ht := RationalPair.ratio hstart (-(pderiv 0 p)) (pderiv 1 p) hn'
  simp only [P,pderiv_map] at hr'
  rw [map_neg (MvPolynomial.map σ.toRingHom)] at ht
  exact ht.congr he'.symm hr'.symm

end
end ZilberPink.Legendre.PlaneGraph
