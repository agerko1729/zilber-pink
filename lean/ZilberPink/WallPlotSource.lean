import ZilberPink.DivisorGeometryCover

/-! # Marked plots parametrized by a complex vector space -/

namespace ZilberPink.Coordinates

open Filter Set Module
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {E L : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup L] [NormedSpace ℂ L]
    {f : E → X} {g : L → E} {x : E} {y : L}

private theorem coordinates [FiniteDimensional ℂ E] (x : E) :
    ∃ (k : ℕ) (u : Vec k → E) (v : E → Vec k), AnalyticAt ℂ u 0 ∧ AnalyticAt ℂ v x ∧
      u 0 = x ∧ v x = 0 ∧ ∀ y, u (v y) = y := by
  let e := (finBasis ℂ E).equivFun.toContinuousLinearEquiv
  exact ⟨_,fun t => x + e.symm t,fun y => e (y - x),
    analyticAt_const.add (e.symm.analyticAt _),(e.analyticAt _).comp (analyticAt_id.sub analyticAt_const),
    by simp, by simp, by simp⟩

namespace ProjectiveModel

def AnalyticSource (M : ProjectiveModel X n) (f : E → X) (x : E) : Prop :=
  ∀ {d : ℕ} (q : Vec d → E), AnalyticAt ℂ q 0 → q 0 = x → M.Plot (f ∘ q)

theorem AnalyticSource.comp (h : M.AnalyticSource f (g y)) (hg : AnalyticAt ℂ g y) :
    M.AnalyticSource (f ∘ g) y := by
  intro d q hq he
  exact h (g ∘ q) (hg.comp_of_eq hq he) (congrArg g he)

theorem AnalyticSource.continuousAt [FiniteDimensional ℂ E] (h : M.AnalyticSource f x) :
    ContinuousAt (M.point ∘ f) x := by
  obtain ⟨k,u,v,hu,hv,hu₀,hv₀,he⟩ := coordinates x
  simpa only [Function.comp_def,he] using (h u hu hu₀).continuousAt_point.comp_of_eq hv.continuousAt hv₀

end ProjectiveModel

namespace WeightEstimate

def MarkedSource (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (H : E → Mat r) (x : E) : Prop :=
  Polarized w a Q (H x) ∧ ∀ {d : ℕ} (q : Vec d → E), AnalyticAt ℂ q 0 → q 0 = x →
    ∃ F, HorizontalFrame a (H ∘ q) F

variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : E → Mat r}

theorem MarkedSource.comp (h : MarkedSource w a Q H (g y)) (hg : AnalyticAt ℂ g y) :
    MarkedSource w a Q (H ∘ g) y := by
  refine ⟨h.1,fun q hq he => ?_⟩
  exact h.2 (g ∘ q) (hg.comp_of_eq hq he) (congrArg g he)

theorem MarkedSource.curve {q : ℂ → E} {t : ℂ} (h : MarkedSource w a Q H (q t)) (hq : AnalyticAt ℂ q t) :
    PuncturedLine.HorizontalAt w a Q (H ∘ q) t := by
  have hh := h.comp hq
  exact ⟨hh.1,hh.2 _ (PuncturedLine.analytic_center t) (PuncturedLine.center_zero t)⟩

theorem MarkedSource.frame [FiniteDimensional ℂ E] (h : MarkedSource w a Q H x) :
    ∃ F : E → Mat r, AnalyticAt ℂ F x ∧ ∀ᶠ y in 𝓝 x, (F y).det ≠ 0 ∧ ∀ p, step a (F y) p = step a (H y) p := by
  obtain ⟨k,u,v,hu,hv,hu₀,hv₀,he⟩ := coordinates x
  obtain ⟨F,hF⟩ := h.2 u hu hu₀
  have ha : AnalyticAt ℂ F 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (hF.analytic i)
  refine ⟨F ∘ v,ha.comp_of_eq hv hv₀,?_⟩
  have ht : Tendsto v (𝓝 x) (𝓝 0) := hv₀ ▸ hv.continuousAt.tendsto
  simpa only [Function.comp_apply,he] using ht.eventually hF.flags

end WeightEstimate
end ZilberPink.Coordinates
