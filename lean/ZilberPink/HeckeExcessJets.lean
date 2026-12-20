import ZilberPink.LegendreAutSystem
import ZilberPink.DiskFlowFinite

/-!
# Algebraic initial constraints for a family of rational differential equations
-/

namespace ZilberPink.Legendre.HeckeExcess

open Filter MvPolynomial
open scoped Topology
noncomputable section
variable {B I : Type}

inductive Expr (v : B → ℂ → I → ℂ) : (B → ℂ → ℂ) → Prop where
  | scalar (a : ℂ) : Expr v (fun _ _ => a)
  | coord (i : I) : Expr v (fun b t => v b t i)
  | add {f g} : Expr v f → Expr v g → Expr v (fun b t => f b t + g b t)
  | mul {f g} : Expr v f → Expr v g → Expr v (fun b t => f b t * g b t)
  | inv {f} : Expr v f → (∀ b, f b 0 ≠ 0) → Expr v (fun b t => (f b t)⁻¹)
  | congr {f g} : Expr v f → (∀ b, f b =ᶠ[𝓝 0] g b) → Expr v g

namespace Expr

variable {v : B → ℂ → I → ℂ} {f g : B → ℂ → ℂ}

theorem ratio (hf : Expr v f) :
    ∃ p q : MvPolynomial I ℂ, ∀ b, eval (v b 0) q ≠ 0 ∧ f b 0 = eval (v b 0) p / eval (v b 0) q := by
  induction hf with
  | scalar a => exact ⟨C a,1,by simp⟩
  | coord i => exact ⟨X i,1,by simp⟩
  | add _ _ ih jh =>
    obtain ⟨p,q,h⟩ := ih
    obtain ⟨u,w,k⟩ := jh
    refine ⟨p*w+u*q,q*w,fun b => ?_⟩
    simp only [map_add,map_mul,(h b).2,(k b).2]
    exact ⟨mul_ne_zero (h b).1 (k b).1,by field_simp [(h b).1,(k b).1]⟩
  | mul _ _ ih jh =>
    obtain ⟨p,q,h⟩ := ih
    obtain ⟨u,w,k⟩ := jh
    exact ⟨p*u,q*w,fun b => by simp [map_mul,(h b).1,(k b).1,(h b).2,(k b).2,div_mul_div_comm]⟩
  | inv _ hn ih =>
    obtain ⟨p,q,h⟩ := ih
    exact ⟨q,p,fun b => ⟨fun he => hn b (by simp [(h b).2,he]),by simp [(h b).2]⟩⟩
  | congr _ he ih =>
    obtain ⟨p,q,h⟩ := ih
    exact ⟨p,q,fun b => ⟨(h b).1,(he b).self_of_nhds.symm.trans (h b).2⟩⟩

theorem neg (hf : Expr v f) : Expr v (fun b t => -f b t) := by
  simpa using (scalar (v:=v) (-1)).mul hf

theorem sub (hf : Expr v f) (hg : Expr v g) : Expr v (fun b t => f b t - g b t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pow (hf : Expr v f) (n : ℕ) : Expr v (fun b t => f b t ^ n) := by
  induction n with
  | zero => simpa using scalar (v:=v) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem polynomial {J : Type} {F : B → ℂ → J → ℂ}
    (h : ∀ j, Expr v (fun b t => F b t j)) (p : MvPolynomial J ℂ) :
    Expr v (fun b t => eval (F b t) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using scalar (v:=v) a
  | add _ _ ih jh => simpa only [map_add] using ih.add jh
  | mul_X _ i ih => simpa only [map_mul,eval_X] using ih.mul (h i)

variable (ha : ∀ b i, AnalyticAt ℂ (fun t => v b t i) 0)
    (hd : ∀ i, Expr v (fun b => deriv (fun t => v b t i)))
include ha

theorem analytic (hf : Expr v f) (b : B) : AnalyticAt ℂ (f b) 0 := by
  induction hf with
  | scalar _ => exact analyticAt_const
  | coord i => exact ha b i
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | inv _ hn ih => exact ih.inv (hn b)
  | congr _ he ih => exact ih.congr (he b)

include hd

theorem diff (hf : Expr v f) : Expr v (fun b => deriv (f b)) := by
  induction hf with
  | scalar _ => exact (scalar 0).congr (fun _ => .of_forall fun t => by simp)
  | coord i => exact hd i
  | add h k ih jh =>
    refine (ih.add jh).congr fun b => ?_
    filter_upwards [(h.analytic ha b).eventually_analyticAt,(k.analytic ha b).eventually_analyticAt] with t ht hu
    exact (deriv_fun_add ht.differentiableAt hu.differentiableAt).symm
  | mul h k ih jh =>
    refine ((ih.mul k).add (h.mul jh)).congr fun b => ?_
    filter_upwards [(h.analytic ha b).eventually_analyticAt,(k.analytic ha b).eventually_analyticAt] with t ht hu
    exact (deriv_fun_mul ht.differentiableAt hu.differentiableAt).symm
  | inv h hn ih =>
    refine (ih.neg.mul ((h.inv hn).pow 2)).congr fun b => ?_
    filter_upwards [(h.analytic ha b).eventually_analyticAt,(h.analytic ha b).continuousAt.eventually_ne (hn b)] with t ht hu
    rw [deriv_fun_inv'' ht.differentiableAt hu,div_eq_mul_inv,inv_pow]
  | congr _ he ih => exact ih.congr fun b => (he b).deriv

theorem iterate (hf : Expr v f) (n : ℕ) : Expr v (fun b => iteratedDeriv n (f b)) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih => simpa only [iteratedDeriv_succ] using ih.diff ha hd

theorem tests (hf : Expr v f) :
    ∃ p : ℕ → MvPolynomial I ℂ, ∀ b, (∀ᶠ t in 𝓝 0, f b t = 0) ↔ ∀ n, eval (v b 0) (p n) = 0 := by
  choose p q h using fun n => (hf.iterate ha hd n).ratio
  refine ⟨p,fun b => ⟨fun he n => ?_,fun he => ?_⟩⟩
  · have hv := (show f b =ᶠ[𝓝 0] (0 : ℂ → ℂ) from he).iteratedDeriv_eq n
    rw [(h n b).2,iteratedDeriv_const_zero] at hv
    exact (div_eq_zero_iff.mp hv).resolve_right (h n b).1
  exact Fuchsian.FilteredLine.DifferentialTests.germ_zero (hf.analytic ha b) fun n =>
    (h n b).2.trans (by rw [he,zero_div])

end Expr
end
end ZilberPink.Legendre.HeckeExcess
