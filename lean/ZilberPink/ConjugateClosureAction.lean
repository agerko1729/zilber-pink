import ZilberPink.ConjugateClosureEntry

/-!
# The differential of an integral polynomial representation
-/

namespace ZilberPink.Fuchsian

open Matrix Filter Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

structure TensorAction (r s : ℕ) where
  F : Mat r → Mat s
  entry : ∀ i j, TensorAction.IntegralEntry (fun X => F X i j)
  one : F 1 = 1
  mul : ∀ X Y, F (X * Y) = F X * F Y

namespace TensorAction

variable {r s : ℕ} (D : TensorAction r s) {T : Mat r}

def rep (r m k : ℕ) (w : ℤ) : TensorAction r (Twist.size r m k w) :=
  ⟨Twist.rep m k w,IntegralEntry.rep m k w,Twist.rep_one ..,Twist.rep_mul m k w⟩

theorem det_ne (hT : T.det ≠ 0) : (D.F T).det ≠ 0 :=
  det_ne_zero_of_left_inverse (show D.F T⁻¹ * D.F T = 1 by rw [← D.mul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hT),D.one])

theorem inv (hT : T.det ≠ 0) : D.F T⁻¹ = (D.F T)⁻¹ := by
  have he : D.F T⁻¹ * D.F T = 1 := by rw [← D.mul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hT),D.one]
  calc
    _ = (D.F T⁻¹ * D.F T) * (D.F T)⁻¹ := by rw [mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (D.det_ne hT)),mul_one]
    _ = _ := by rw [he,one_mul]

theorem analytic (X : Mat r) : AnalyticAt ℂ D.F X := by
  have he : D.F = fun M => ∑ i, ∑ j, D.F M i j • (Matrix.single i j 1 : Mat s) := by
    funext M
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
    exact matrix_eq_sum_single _
  rw [he]
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    ((D.entry i j).analytic X).smul analyticAt_const

def dF : Mat r →L[ℂ] Mat s := fderiv ℂ D.F 1

theorem map (σ : ArithmeticAut) (X : Mat r) : σ.toRingHom.mapMatrix (D.F X) = D.F (σ.toRingHom.mapMatrix X) :=
  Matrix.ext fun i j => (D.entry i j).map σ X

theorem dmap (σ : ArithmeticAut) (X : Mat r) : σ.toRingHom.mapMatrix (D.dF X) = D.dF (σ.toRingHom.mapMatrix X) := by
  ext i j
  have hd (Y) : fderiv ℂ (fun T => D.F T i j) 1 Y = D.dF Y i j := by
    change fderiv ℂ ((LogDegree.entry i j) ∘ D.F) 1 Y = _
    erw [fderiv_comp (1 : Mat r) (LogDegree.entry i j).differentiableAt (D.analytic 1).differentiableAt,ContinuousLinearMap.fderiv]
    rfl
  change σ (D.dF X i j) = D.dF _ i j
  rw [← hd,← hd,(D.entry i j).dmap σ X]

theorem left (X Y : Mat r) : fderiv ℂ D.F X (Y * X) = D.dF Y * D.F X := by
  have h := ((hasDerivAt_id' (0:ℂ)).smul_const Y).const_add (1 : Mat r)
  let c := fun t : ℂ => 1 + t • Y
  have hc : HasDerivAt c Y 0 := by simpa only [one_smul] using h
  have h₀ : c 0 = 1 := by simp [c]
  have h₁ := (D.analytic (c 0 * X)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 (hc.mul_const X)
  have h₂ := ((D.analytic (c 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hc).mul_const (D.F X)
  have he := h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall fun t => D.mul (c t) X))
  simpa only [h₀,one_mul,dF] using he

theorem right (X Y : Mat r) : fderiv ℂ D.F X (X * Y) = D.F X * D.dF Y := by
  have h := ((hasDerivAt_id' (0:ℂ)).smul_const Y).const_add (1 : Mat r)
  let c := fun t : ℂ => 1 + t • Y
  have hc : HasDerivAt c Y 0 := by simpa only [one_smul] using h
  have h₀ : c 0 = 1 := by simp [c]
  have h₁ := (D.analytic (X * c 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 (hc.const_mul X)
  have h₂ := ((D.analytic (c 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hc).const_mul (D.F X)
  have he := h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall fun t => D.mul X (c t)))
  simpa only [h₀,mul_one,dF] using he

end TensorAction
end
end ZilberPink.Fuchsian
