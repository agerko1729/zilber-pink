import ZilberPink.DirichletDerivatives

/-!
# Differentiation and conjugation
-/

namespace ZilberPink.Energy.Dirichlet

open Filter
open scoped Topology ContDiff

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  {f g : E → F} {x : E}

omit [NormedSpace ℂ F] in
theorem Smooth.clm (h : Smooth f x) (L : F →L[ℝ] F) : Smooth (L ∘ f) x :=
  h.mono fun _ hy => L.contDiff.contDiffAt.comp _ hy

theorem W_anti (L : F →L[ℝ] F) (hL : ∀ x, L (Complex.I • x) = -(Complex.I • L x))
    (v : E × E) (hf : Smooth f x) (he : L ∘ f =ᶠ[𝓝 x] g) :
    L (W v f x) = W (bar v) g x := by
  rw [← W_congr (bar v) he]
  simp only [W,Pi.add_apply,Pi.smul_apply,D,bar,(L.hasFDerivAt.comp x hf.diff.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply,map_neg,map_add,smul_neg,hL]

variable {a : E → ℂ}

theorem Smooth.conj (ha : Smooth a x) : Smooth (star a) x := ha.clm Complex.conjCLE.toContinuousLinearMap

theorem W_conj (v : E × E) (ha : Smooth a x) : W v (star a) x = star (W (bar v) a x) := by
  have hz := W_anti Complex.conjCLE.toContinuousLinearMap (fun y => by
    change star (Complex.I * y) = -(Complex.I * star y)
    simp [mul_comm]) (bar v) ha (g := star a) (Eventually.of_forall fun _ => rfl)
  rw [bar_bar] at hz
  exact hz.symm

theorem Smooth.inv (ha : Smooth a x) (hn : a x ≠ 0) : Smooth a⁻¹ x :=
  (ha.and (ha.at.continuousAt.eventually_ne hn)).mono fun _ h => h.1.inv h.2

theorem W_inv (v : E × E) (ha : Smooth a x) (hn : a x ≠ 0) : W v a⁻¹ x = - W v a x / (a x)^2 := by
  have he : a * a⁻¹ =ᶠ[𝓝 x] fun _ => 1 := (ha.at.continuousAt.eventually_ne hn).mono fun _ h => mul_inv_cancel₀ h
  have hz := W_congr v he
  rw [W_mul v ha (ha.inv hn),W_const,Pi.inv_apply] at hz
  field_simp at hz ⊢
  linear_combination hz

end
end ZilberPink.Energy.Dirichlet
