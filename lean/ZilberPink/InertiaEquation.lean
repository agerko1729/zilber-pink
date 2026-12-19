import ZilberPink.ImplicitRoot

/-!
# A polynomial equation in one parameter and one value
-/

namespace ZilberPink.RiemannCover.Inertia

open Function Set Filter Polynomial
open scoped Topology
noncomputable section

abbrev Equation := Polynomial (Polynomial ℂ)

namespace Equation

def atPair (p : Equation) (t w : ℂ) := p.eval₂ (evalRingHom t) w

def twist (p : Equation) (σ : ℂ ≃+* ℂ) : Equation :=
  p.map (Polynomial.mapRingHom σ.toRingHom)

theorem atPair_twist (p : Equation) (σ : ℂ ≃+* ℂ) (t w : ℂ) :
    (twist p σ).atPair (σ t) (σ w) = σ (atPair p t w) := by
  have he : (evalRingHom (σ t)).comp (Polynomial.mapRingHom σ.toRingHom) =
      σ.toRingHom.comp (evalRingHom t) := by
    apply RingHom.ext
    intro q
    exact Polynomial.eval_map_apply (p := q) σ.toRingHom t
  unfold twist atPair
  rw [eval₂_map,he]
  exact (Polynomial.hom_eval₂ _ _ _ _).symm

theorem analytic (p : Equation) (a : ℂ × ℂ) :
    AnalyticAt ℂ (fun z : ℂ × ℂ => atPair p z.2 z.1) a := by
  simp only [atPair,eval₂_eq_sum_range]
  refine Finset.analyticAt_fun_sum _ fun j _ => ?_
  exact ((AnalyticAt.aeval_polynomial analyticAt_snd (p.coeff j)).fun_mul
    (analyticAt_fst.fun_pow j))

theorem analytic_graph (p : Equation) {f : ℂ → ℂ} {t : ℂ} (hf : AnalyticAt ℂ f t) :
    AnalyticAt ℂ (fun z => atPair p z (f z)) t :=
  (analytic p (f t,t)).comp_of_eq (hf.prod analyticAt_id) rfl

theorem simple {p : Equation} {t w : ℂ}
    (he : atPair p t w = 0) (hd : atPair p.derivative t w ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g t ∧ g t = w ∧ ∀ᶠ z in 𝓝 t, atPair p z (g z) = 0 := by
  have h : HasDerivAt (atPair p t) (atPair p.derivative t w) w := by
    unfold atPair
    simpa only [eval₂_eq_eval_map,derivative_map] using (p.map (evalRingHom t)).hasDerivAt w
  obtain ⟨g,hg,h₀,hr⟩ := Coordinates.analytic_simple_root (analytic p (w,t)) he h hd
  refine ⟨g,hg,h₀,?_⟩
  have hv : Tendsto (fun z => (g z,z)) (𝓝 t) (𝓝 (w,t)) := by
    rw [← h₀]
    exact (hg.continuousAt.prodMk continuousAt_id).tendsto
  exact (hv.eventually hr).mono fun z hz => hz.mpr rfl

theorem divide {p : Equation} {b : ℂ} (h : ∀ w, atPair p b w = 0) :
    ∃ q : Equation, p = C (X-C b) * q := by
  have he : p.map (evalRingHom b) = 0 := Polynomial.funext fun w => by
    rw [eval_map,eval_zero]
    exact h w
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  apply dvd_iff_isRoot.mpr
  change (evalRingHom b) (p.coeff i) = 0
  rw [← coeff_map,he,coeff_zero]

theorem constant {p : Equation} {b v : ℂ} (h : ∀ w, atPair p.derivative b w = 0)
    (hv : atPair p b v = 0) : ∀ w, atPair p b w = 0 := by
  have hd : (p.map (evalRingHom b)).derivative = 0 := Polynomial.funext fun w => by
    rw [derivative_map,eval_map,eval_zero]
    exact h w
  intro w
  unfold atPair at hv ⊢
  rw [← eval_map,eq_C_of_derivative_eq_zero hd,eval_C] at hv ⊢
  exact hv

end Equation

end
end ZilberPink.RiemannCover.Inertia
