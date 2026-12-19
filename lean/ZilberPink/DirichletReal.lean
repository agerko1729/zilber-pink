import ZilberPink.DirichletDirections

/-!
# Real coordinate formulas on the parameter plane
-/

namespace ZilberPink.Energy.Dirichlet

open Filter
open scoped Topology

noncomputable section

variable {t : ℂ} {q : ℂ → ℂ} {f : ℂ → ℝ}

def cx (f : ℂ → ℝ) (t : ℂ) : ℂ := f t

theorem Smooth.cx (h : Smooth f t) : Smooth (cx f) t :=
  h.mono fun _ hh => Complex.ofRealCLM.contDiff.contDiffAt.comp _ hh

theorem D_cx (h : Smooth f t) (v : ℂ) : D v (cx f) t = Weak.partialDeriv v f t := by
  change fderiv ℝ (Complex.ofRealCLM ∘ f) t v = _
  rw [(Complex.ofRealCLM.hasFDerivAt.comp t h.diff.hasFDerivAt).fderiv]
  rfl

theorem W_hol (q : ℂ → ℂ) : W hol q = D 1 q - Complex.I • D Complex.I q := by
  funext x
  simp only [W,hol,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,D,map_neg,smul_neg,sub_eq_add_neg]

theorem W_cx (h : Smooth f t) :
    W hol (cx f) t = ⟨Weak.partialDeriv 1 f t,-Weak.partialDeriv Complex.I f t⟩ := by
  rw [W_hol,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,D_cx h,D_cx h]
  apply Complex.ext <;> simp

theorem mixed_hol (h : Smooth q t) :
    mixed hol q t = D 1 (D 1 q) t + D Complex.I (D Complex.I q) t := by
  rw [mixed,W_hol,W_sub (bar hol) (h.D 1) ((h.D Complex.I).scale _),W_scale _ _ (h.D Complex.I)]
  simp only [W,bar,hol,neg_neg,Pi.add_apply,Pi.smul_apply,smul_eq_mul,D_comm h Complex.I 1]
  rw [mul_add,← mul_assoc,Complex.I_mul_I]
  ring

theorem mixed_cx (h : Smooth f t) : mixed hol (cx f) t = Weak.lap f t := by
  have hs (v : ℂ) : D v (D v (cx f)) t = Weak.partialDeriv v (Weak.partialDeriv v f) t := by
    have he : D v (cx f) =ᶠ[𝓝 t] cx (D v f) := h.near.mono fun _ hh => D_cx hh v
    have hd : D v (D v (cx f)) t = D v (cx (D v f)) t := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) he.fderiv_eq
    exact hd.trans (D_cx (h.D v) v)
  rw [mixed_hol h.cx,hs,hs,Weak.lap,Complex.ofReal_add]

theorem real_variation_inequality (h : Smooth f t) (hp : 0 < f t)
    (hb : ∀ c : ℂ, 4 * (star c * W hol (cx f) t).re ≤
      (mixed hol (cx f) t).re + 2 * ‖c‖^2 * f t) :
    2 * (Weak.partialDeriv 1 f t ^ 2 + Weak.partialDeriv Complex.I f t ^ 2) ≤ f t * Weak.lap f t := by
  let a := W hol (cx f) t
  have hh := hb (a / (f t : ℂ))
  have he : star (a / (f t : ℂ)) * a = (‖a‖^2 / f t : ℝ) := by
    rw [star_div₀,div_mul_eq_mul_div,mul_comm (star a),Complex.star_def,Complex.mul_conj,
      Complex.conj_ofReal,Complex.ofReal_div,Complex.sq_norm]
  rw [he,mixed_cx h,Complex.ofReal_re,Complex.ofReal_re,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp] at hh
  field_simp at hh
  rw [show a = _ from W_cx h,Complex.sq_norm,Complex.normSq_apply] at hh
  dsimp only at hh
  linarith only [hh]

end
end ZilberPink.Energy.Dirichlet
