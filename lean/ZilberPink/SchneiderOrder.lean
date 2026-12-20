import ZilberPink.SchneiderOperator
import ZilberPink.SchneiderUnivariate

/-!
# Order of a tangency polynomial along two integral curves
-/

namespace ZilberPink.Schneider

open Legendre.AtInfinity Legendre.CuspBalance Polynomial Filter
open scoped Topology
noncomputable section

variable {f g : ℂ → ℂ} {A B : Polynomial ℂ} {P R : Bivar}

def pull (f g : ℂ → ℂ) (Q : Bivar) (t : ℂ) := value Q (f t) (g t)
def ord (f g : ℂ → ℂ) (Q : Bivar) := analyticOrderAt (pull f g Q) 0

theorem pull_C (p : Polynomial ℂ) : pull f g (C p) = fun t => p.eval (g t) :=
  funext fun _ => eval₂_C ..

theorem pull_map_C (p : Polynomial ℂ) : pull f g (p.map C) = fun t => p.eval (f t) := by
  funext t
  have he : (evalRingHom (g t)).comp C = RingHom.id ℂ := RingHom.ext fun _ => eval_C
  rw [pull,value,eval₂_map,he]
  rfl

theorem ord_add (P Q : Bivar) : min (ord f g P) (ord f g Q) ≤ ord f g (P+Q) := by
  have he : pull f g (P+Q) = pull f g P + pull f g Q := funext fun t => value_add P Q _ _
  unfold ord
  rw [he]
  exact le_analyticOrderAt_add

variable (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
include hf hg

theorem ord_mul (P Q : Bivar) : ord f g (P*Q) = ord f g P + ord f g Q := by
  have he : pull f g (P*Q) = pull f g P * pull f g Q := funext fun t => value_mul P Q _ _
  unfold ord
  rw [he]
  exact analyticOrderAt_mul (analyticAt_value hf hg P) (analyticAt_value hf hg Q)

theorem order_tangency (P : Bivar)
    (h : ∀ᶠ t in 𝓝 0, (deriv f t)^2 = A.eval (f t) ∧ (deriv g t)^2 = B.eval (g t)) :
    analyticOrderAt (deriv (pull f g P)) 0 ≤ ord f g (tangency A B P) := by
  let u := pull f g P.derivative * deriv f - pull f g (partialY P) * deriv g
  have ha : AnalyticAt ℂ u 0 :=
    ((analyticAt_value hf hg _).mul hf.deriv).sub ((analyticAt_value hf hg _).mul hg.deriv)
  have he : pull f g (tangency A B P) =ᶠ[𝓝 0] deriv (pull f g P) * u := by
    filter_upwards [h,hf.eventually_analyticAt,hg.eventually_analyticAt] with t ht h₁ h₂
    have hh := (hasDerivAt_value h₁.differentiableAt.hasDerivAt h₂.differentiableAt.hasDerivAt P).deriv
    change deriv (pull f g P) t = _ at hh
    simp only [Pi.mul_apply,hh,u,Pi.sub_apply,pull,value_tangency,← ht.1,← ht.2]
    ring
  have ht : AnalyticAt ℂ (pull f g P) 0 := analyticAt_value hf hg P
  rw [ord,analyticOrderAt_congr he,analyticOrderAt_mul ht.deriv ha]
  exact le_self_add
end
end ZilberPink.Schneider
