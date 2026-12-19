import ZilberPink.DirichletReal

/-!
# Laplacian after multiplying by the square of a harmonic weight
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Filter
open scoped Topology
noncomputable section

variable {f h : ℂ → ℝ} {t : ℂ}

def drift (h : ℂ → ℝ) (t : ℂ) : ℂ := ⟨D 1 h t / h t,-D Complex.I h t / h t⟩

private theorem lap_mul (hh : Smooth h t) (hf : Smooth f t) :
    Weak.lap (h*f) t = Weak.lap h t * f t + h t * Weak.lap f t +
      2 * (D 1 h t * D 1 f t + D Complex.I h t * D Complex.I f t) := by
  have hd (v : ℂ) : D v (D v (h*f)) t =
      D v (D v h) t * f t + h t * D v (D v f) t + 2*D v h t*D v f t := by
    have he : D v (h*f) =ᶠ[𝓝 t] h * D v f + f * D v h := by
      filter_upwards [hh.near,hf.near] with x hx hy
      exact DFunLike.congr_fun (hx.diff.hasFDerivAt.mul hy.diff.hasFDerivAt).fderiv v
    have ht := (hh.diff.hasFDerivAt.mul (hf.D v).diff.hasFDerivAt).add
      (hf.diff.hasFDerivAt.mul (hh.D v).diff.hasFDerivAt)
    have hu := DFunLike.congr_fun (ht.congr_of_eventuallyEq he).fderiv v
    change D v (D v (h*f)) t = h t * D v (D v f) t + D v f t * D v h t +
      (f t * D v (D v h) t + D v h t * D v f t) at hu
    rw [hu]
    ring
  change D 1 (D 1 _) t + D Complex.I (D Complex.I _) t = (D 1 (D 1 _) t + D Complex.I (D Complex.I _) t) * _ +
    _ * (D 1 (D 1 _) t + D Complex.I (D Complex.I _) t) + _
  rw [hd,hd]
  ring

def weight (h f : ℂ → ℝ) := h*h*f

theorem smooth_weight (hh : Smooth h t) (hf : Smooth f t) : Smooth (weight h f) t :=
  (hh.and hf).mono fun _ hy => (hy.1.mul hy.1).mul hy.2

theorem lap_weight (hh : Smooth h t) (hf : Smooth f t) (hn : h t ≠ 0) :
    Weak.lap (weight h f) t = 2*h t*f t * Weak.lap h t +
      h t ^ 2 * (Weak.lap f t + 4 * (star (drift h t) * W hol (cx f) t).re + 2 * ‖drift h t‖^2 * f t) := by
  have ha : Smooth (h*h) t := hh.mono fun _ hx => hx.mul hx
  have hd (v : ℂ) : D v (h*h) t = 2*h t*D v h t := by
    have he := DFunLike.congr_fun (hh.diff.hasFDerivAt.mul hh.diff.hasFDerivAt).fderiv v
    change D v (h*h) t = h t * D v h t + h t * D v h t at he
    rw [he]
    ring
  rw [weight,lap_mul ha hf,lap_mul hh hh,hd,hd,Pi.mul_apply,W_cx hf,Complex.mul_re,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.sq_norm,Complex.normSq_apply]
  simp only [drift,Weak.partialDeriv,D]
  field_simp
  ring

end
end ZilberPink.Energy.Dirichlet.Weighted
