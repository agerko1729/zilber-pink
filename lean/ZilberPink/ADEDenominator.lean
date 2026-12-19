import ZilberPink.ADEMatch
import ZilberPink.ADBConstant

/-! # Denominators of transported logarithms -/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Filter Matrix FixedSpan
open scoped Topology

variable {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {α : Type*}
    {E F : GradedEnd w a} {l : Filter α} {t s : α → ℂ} {e : α → RationalChange r}

private theorem mul_integral {A B : Mat r} (hA : Integral A) (hB : Integral B) : Integral (A*B) := by
  choose a ha using hA
  choose b hb using hB
  exact fun i j => ⟨∑ k, a i k * b k j,by simp [Matrix.mul_apply,ha,hb]⟩

theorem Match.return_integral (h : E.Match F l t s e) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ᶠ b in l, Integral (c • F.R (e b)) := by
  obtain ⟨c,hc,hi⟩ := FixedSpan.clear (v := F.N) (fun i j =>
    rational_of_fixed fun σ => congrArg (fun T : Mat r => T i j) (F.rat σ))
  refine ⟨c,hc,h.integral.mono fun b hb => ?_⟩
  rw [R,← smul_mul_assoc,← mul_smul_comm]
  exact mul_integral (mul_integral hb.2 hi) hb.1

theorem return_real (F : GradedEnd w a) (e : RationalChange r) :
    (F.R e).map (starRingEnd ℂ) = F.R e := by
  have he (e : RationalChange r) : e.l.map (starRingEnd ℂ) = e.l := by
    ext i j
    obtain ⟨q,hq⟩ := e.l_rat i j
    simp [← hq]
  rw [R,Matrix.map_mul,Matrix.map_mul,F.rel.n.1,he,show e.v.map (starRingEnd ℂ) = e.v from he e.reverse]

end ZilberPink.Coordinates.SplitLimit.GradedEnd
