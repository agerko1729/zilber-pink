import ZilberPink.SpinJetCompare
import ZilberPink.SpinJetImplicit

/-!
# The cleared infinitesimal identities of a projective comparison
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Infinitesimal
variable {r : ℕ} {δ : ArithmeticDerivation} {x : ℂ} {A B F : ℂ → Mat r} {f : ℂ → ℂ}

structure Sample (δ : ArithmeticDerivation) (F B : ℂ → Mat r) (t : ℂ) : Prop where
  det : (F t).det ≠ 0
  drift : ∀ n, Motion δ n t F (transportJet F B (discrepancy δ F B t))
  analytic : AnalyticAt ℂ B t

theorem Sample.source (h : Sample δ F B x) : AnalyticAt ℂ F x := (h.drift 0).left

theorem Sample.of_system {P : Finset ℂ} (hA : Regular P A) (hx : x ∉ P)
    (hB : ∀ᶠ t in 𝓝 x, SolvesAt A (arithVel δ A) B t)
    (hF : ∀ᶠ t in 𝓝 x, LinearAt A F t) (hd : (F x).det ≠ 0) : Sample δ F B x :=
  ⟨hd,motion_of_solution (fun _ => Drift.regular hA hx) hB hF hd,analytic_of_solves hB⟩

open MvPolynomial

theorem analytic_eval_branch (hf : AnalyticAt ℂ f x) (p : MvPolynomial (Fin 2) ℂ) :
    AnalyticAt ℂ (fun t => eval ![t,f t] p) x := by
  apply AnalyticAt.aeval_mvPolynomial _ p
  intro i
  fin_cases i
  · exact analyticAt_id
  exact hf

theorem analytic_bridgeSpeed (hf : AnalyticAt ℂ f x) (ht : Sample δ F B x) (hu : Sample δ F B (f x))
    (R : Mat r) : AnalyticAt ℂ (fun t => bridgeSpeed F R t (f t)) x :=
  ((hu.source.deriv.comp hf).mul analyticAt_const).mul (LogDegree.analytic_inverse ht.source ht.det)

theorem analytic_bridgeVariation (hf : AnalyticAt ℂ f x) (ht : Sample δ F B x) (hu : Sample δ F B (f x))
    (R M : Mat r) : AnalyticAt ℂ (fun t => bridgeVariation F B R M t (f t)) x := by
  have h (T : Mat r) : AnalyticAt ℂ (fun t => bridge F T t (f t)) x :=
    ((hu.source.comp hf).mul analyticAt_const).mul (LogDegree.analytic_inverse ht.source ht.det)
  exact (((hu.analytic.comp hf).mul (h R)).sub ((h R).mul ht.analytic)).add (h M)

theorem cleared_comparison (δ : ArithmeticDerivation) (p : MvPolynomial (Fin 2) ℂ) :
    ∃ d : MvPolynomial (Fin 2) ℂ, ∀ {x : ℂ} (R : RationalChange r) (i j : Fin r),
      AnalyticAt ℂ f x → Sample δ F B x → Sample δ F B (f x) →
      (∀ᶠ t in 𝓝 x, eval ![t,f t] p = 0) → (∀ᶠ t in 𝓝 x, bridge F R.l t (f t) i j = 0) →
      ∀ᶠ t in 𝓝 x,
        eval ![t,f t] (pderiv 1 p) *
          bridgeVariation F B R.l (deltaAction (discrepancy δ F B) R.l x (f x)) t (f t) i j =
          bridgeSpeed F R.l t (f t) i j * eval ![t,f t] d := by
  obtain ⟨d,h⟩ := Drift.exists_plane δ p
  refine ⟨d,fun {x} R i j hf ht hu he hr => ?_⟩
  have hd := LogDegree.analytic_entry (analytic_bridgeSpeed hf ht hu R.l) i j
  apply Drift.implicit (δ:=δ) hf (analytic_eval_branch hf (pderiv 1 p)) hd
  · exact fun k => (h k).congr he .rfl
  intro n g hg
  have hh := motion_bridge R (ht.drift n) (hu.drift n) ht.det hg i j
  refine hh.congr hr (.of_forall fun t => ?_)
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,deltaAction]
  rw [mul_comm (g t)]

end
end ZilberPink.Fuchsian.SpinSquare
