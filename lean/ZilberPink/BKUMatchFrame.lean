import ZilberPink.BKUMatchSegment
import ZilberPink.FlatFormSteps
import ZilberPink.DiskFlowConst

/-!
# Derivatives of changes between two fundamental matrices
-/

namespace ZilberPink.CurveMatch

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Fuchsian
open scoped Matrix.Norms.Frobenius
variable {r n : ℕ} {P Q : Finset ℂ} {A : ℂ → Mat r} {B : ℂ → Mat n}

open DiskFlow
variable {U : ℂ → Mat r} {W : ℂ → Mat n} {x y : ℂ} {i : Fin n} {j : Fin r}

def frame (U : ℂ → Mat r) (W : ℂ → Mat n) (x y : ℂ) (T : Retract.Rect n r) := W y * T * (U x)⁻¹

theorem frame_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z : E} {f g : E → ℂ} {L : E → Retract.Rect n r} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (hl : AnalyticAt ℂ L z) (hu : AnalyticAt ℂ U (f z)) (hw : AnalyticAt ℂ W (g z))
    (hn : (U (f z)).det ≠ 0) : AnalyticAt ℂ (fun t => frame U W (f t) (g t) (L t)) z :=
  analytic_mul (analytic_mul (hw.comp hg) hl) ((LogDegree.analytic_inverse hu hn).comp hf)

theorem frame_derivative {z a b : ℂ} {f g : ℂ → ℂ} {L : ℂ → Retract.Rect n r} {M : Retract.Rect n r}
    (hf : HasDerivAt f a z) (hg : HasDerivAt g b z) (hl : HasDerivAt L M z)
    (hu : Fundamental A U (f z)) (hw : Fundamental B W (g z)) :
    let T := frame U W (f z) (g z) (L z)
    HasDerivAt (fun t => frame U W (f t) (g t) (L t))
      (b • (B (g z) * T) + frame U W (f z) (g z) M - a • (T * A (f z))) z := by
  have hi := (inverse_derivative hu.2 hu.1).scomp z hf
  apply (Retract.derivative_mul (Retract.derivative_mul (hw.2.scomp z hg) hl) hi).congr_deriv
  simp only [frame,comp_apply,Matrix.add_mul,Matrix.neg_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu.1),Matrix.mul_one,Matrix.mul_neg,smul_neg,sub_eq_add_neg]

theorem frame_ode {f : ℂ → ℂ} {T : Retract.Rect n r}
    (hf : AnalyticAt ℂ f 0) (hu : ∀ᶠ t in 𝓝 (f 0), Fundamental A U t)
    (hw : ∀ᶠ t in 𝓝 y, Fundamental B W t) :
    let G := fun t => frame U W (f t) (y+t) T
    ∀ᶠ t in 𝓝 0, HasDerivAt G (B (y+t) * G t - deriv f t • (G t * A (f t))) t := by
  have ht : Tendsto (fun t : ℂ => y+t) (𝓝 0) (𝓝 y) := by
    simpa only [add_zero] using ((hasDerivAt_id' 0).const_add y).continuousAt.tendsto
  filter_upwards [hf.eventually_analyticAt,hf.continuousAt.eventually hu,ht.eventually hw] with t h hU hW
  simpa only [frame,one_smul,Matrix.mul_zero,Matrix.zero_mul,add_zero] using
    (frame_derivative h.differentiableAt.hasDerivAt ((hasDerivAt_id' t).const_add y)
      (hasDerivAt_const t T) hU hW)

end
end ZilberPink.CurveMatch
