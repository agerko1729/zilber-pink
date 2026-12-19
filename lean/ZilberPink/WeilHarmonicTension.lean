import ZilberPink.WeilHarmonicConjugation

/-!
# The Weil metric has zero tension

Torsion symmetry expresses twice the tension as a sum of
ordinary Wirtinger derivatives. The two derivatives of the
grading enter with opposite signs.
-/

namespace ZilberPink.Coordinates.WeilHarmonic

open Matrix Filter Set Function Energy.Dirichlet PuncturedLine SplitAnalytic
open scoped Matrix.Norms.Frobenius Topology ComplexOrder

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : ℂ → Mat r} {x : ℂ}

theorem tension_zero (h : ∀ᶠ z in 𝓝 x, HorizontalAt w a Q B z) :
    tension (metric w a Q B) x = 0 := by
  let H := metric w a Q B
  let A := grading w a B
  have hg : MetricGerm H x := germ h
  have ha : Smooth A x := smooth_grade h
  have h₁ : Energy.Dirichlet.speed H hol =ᶠ[𝓝 x] -W hol A := h.eventually_nhds.mono fun _ hz => speed_grade hz
  have h₂ : Energy.Dirichlet.speed H (bar hol) =ᶠ[𝓝 x] W (bar hol) A := h.eventually_nhds.mono fun _ hz => anti_grade hz
  have he : tension H x + tension H x = 0 := by
    change cov H (bar hol) (Energy.Dirichlet.speed H hol) x + cov H (bar hol) (Energy.Dirichlet.speed H hol) x = 0
    nth_rw 2 [torsion hg (bar hol) hol]
    rw [cov_apply,cov_apply,W_congr _ h₁,W_congr _ h₂,W_neg _ (ha.W hol),W_comm (bar hol) hol ha]
    simp only [smul_sub]
    abel
  ext i j
  have ht := congrFun (congrFun he i) j
  change tension H x i j + tension H x i j = 0 at ht
  change tension H x i j = 0
  linear_combination ht / 2

end
end ZilberPink.Coordinates.WeilHarmonic
