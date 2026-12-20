import ZilberPink.SpinJetChain

/-!
# Coefficient variation of a rational germ
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Drift

variable {δ : ArithmeticDerivation} {x : ℂ} {n : ℕ} {f g u v : ℂ → ℂ}

theorem reciprocal (hx : x ≠ 0) : Drift δ n x (fun t => t⁻¹) (fun _ => 0) := by
  have ha : AnalyticAt ℂ (fun t : ℂ => t⁻¹) x := analyticAt_id.inv hx
  induction n with
  | zero => exact init ha analyticAt_const
  | succ n ih =>
    refine succ ha analyticAt_const ?_ ?_
    · have hd := δ.leibniz x x⁻¹
      rw [mul_inv_cancel₀ hx,δ.map_one_eq_zero,smul_eq_mul,smul_eq_mul] at hd
      rw [deriv_inv,zero_add]
      field_simp at hd ⊢
      linear_combination -hd
    refine (zero.sub (ih.mul ih)).congr ?_ ?_
    · exact .of_forall fun _ => by simp [deriv_inv,pow_two]
    exact .of_forall fun _ => by simp

theorem polynomial (δ : ArithmeticDerivation) (p : Polynomial ℂ) :
    ∃ h : ℂ → ℂ, ∀ n x, Drift δ n x (fun t => p.eval t) h := by
  induction p using Polynomial.induction_on with
  | C c => exact ⟨fun _ => δ c,fun n x => by simpa using const (δ:=δ) (n:=n) (x:=x) c⟩
  | add a b ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact ⟨_,fun n x => by simpa only [Polynomial.eval_add] using (hu n x).add (hv n x)⟩
  | monomial k c h =>
    obtain ⟨u,hu⟩ := h
    refine ⟨fun t => u t * t,fun n x => ?_⟩
    simpa only [pow_succ,←mul_assoc,Polynomial.eval_mul,Polynomial.eval_X,id_eq,mul_zero,add_zero]
      using (hu n x).mul ident

theorem rational {p q : Polynomial ℂ} (h : ∀ᶠ t in 𝓝 x, f t = p.eval t / q.eval t)
    (hq : q.eval x ≠ 0) : Drift δ n x f (fun t => δ (f t) - δ t * deriv f t) := by
  obtain ⟨u,hu⟩ := polynomial δ p
  obtain ⟨v,hv⟩ := polynomial δ q
  let g := fun t => u t * (q.eval t)⁻¹ + p.eval t * (0 + deriv (fun s : ℂ => s⁻¹) (q.eval t) * v t)
  have he : ∀ᶠ t in 𝓝 x, ∀ k, Drift δ k t f g := by
    filter_upwards [h.eventually_nhds,(hv 0 x).left.continuousAt.eventually_ne hq] with t ht hn k
    refine ((hu k t).mul ((reciprocal hn).comp (hv k t))).congr ?_ .rfl
    exact ht.mono fun _ he => (div_eq_mul_inv _ _).symm.trans he.symm
  refine (he.self_of_nhds n).congr .rfl ?_
  filter_upwards [he] with t ht
  rw [(ht 1).value,add_sub_cancel_right]

end Drift
end
end ZilberPink.Fuchsian.SpinSquare
