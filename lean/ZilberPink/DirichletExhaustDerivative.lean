import ZilberPink.DirichletExhaustClip
import ZilberPink.DirichletExhaustBlend

/-!
# Differential of clipping and interpolation for a C¹ metric
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Matrix Hermitian Set
open scoped Topology Matrix.Norms.Frobenius ComplexOrder

noncomputable section

variable {r : ℕ} {H K : ℂ → Mat r} {z : ℂ} {s : ℝ} {f : ℂ → ℝ}

theorem smoothInv (hh : ContDiffAt ℝ 1 H z) (h : (H z).PosDef) : ContDiffAt ℝ 1 H⁻¹ z := by
  rw [show H⁻¹ = Ring.inverse ∘ H from funext fun _ => nonsing_inv_eq_ringInverse _]
  exact (contDiffAt_ringInverse ℝ h.isUnit.unit).comp z hh

theorem derivativeInv (hh : ContDiffAt ℝ 1 H z) (h : (H z).PosDef) (v : ℂ) :
    fderiv ℝ H⁻¹ z v = invVel (H z) (fderiv ℝ H z v) := by
  have hd := (smoothInv hh h).differentiableAt one_ne_zero
  have he : H⁻¹ * H =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [hh.continuousAt (Units.isOpen.mem_nhds h.isUnit)] with x hx
    exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hx)
  have hf := (hd.hasFDerivAt.mul' (hh.differentiableAt one_ne_zero).hasFDerivAt)
  have hv := congrArg (fun L : ℂ →L[ℝ] Mat r => L v)
    ((hf.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_const (1 : Mat r) z))
  change (H z)⁻¹ * fderiv ℝ H z v + fderiv ℝ H⁻¹ z v * H z = 0 at hv
  have ht := congrArg (fun A => A * (H z)⁻¹) (eq_neg_of_add_eq_zero_right hv)
  simpa only [invVel,mul_assoc,mul_nonsing_inv _ (unitdet h),mul_one,neg_mul] using ht

def clipField (s : ℝ) (H K : ℂ → Mat r) := (H⁻¹ + s • K⁻¹)⁻¹ + s • K

theorem smoothClip (hh : ContDiffAt ℝ 1 H z) (hk : ContDiffAt ℝ 1 K z)
    (h : (H z).PosDef) (k : (K z).PosDef) (hs : 0 < s) : ContDiffAt ℝ 1 (clipField s H K) z := by
  have hw : ContDiffAt ℝ 1 (H⁻¹ + s • K⁻¹) z := (smoothInv hh h).add ((smoothInv hk k).const_smul s)
  exact (smoothInv hw (h.inv.add (k.inv.smul hs))).add (hk.const_smul s)

theorem derivativeClip (hh : ContDiffAt ℝ 1 H z) (hk : ContDiffAt ℝ 1 K z)
    (h : (H z).PosDef) (k : (K z).PosDef) (hs : 0 < s) (v : ℂ) :
    fderiv ℝ (clipField s H K) z v = clipVel s (H z) (K z) (fderiv ℝ H z v) (fderiv ℝ K z v) := by
  have ha := smoothInv hh h
  have hb := smoothInv hk k
  have hw : ContDiffAt ℝ 1 (H⁻¹ + s • K⁻¹) z := ha.add (hb.const_smul s)
  have hp : ((H⁻¹ + s • K⁻¹) z).PosDef := h.inv.add (k.inv.smul hs)
  have he (A B : ℂ → Mat r) (a : ContDiffAt ℝ 1 A z) (b : ContDiffAt ℝ 1 B z) :
      fderiv ℝ (A + s • B) z v = fderiv ℝ A z v + s • fderiv ℝ B z v := by
    have hd := b.differentiableAt one_ne_zero
    have hy := (a.differentiableAt one_ne_zero).hasFDerivAt.add (hd.hasFDerivAt.const_smul s)
    exact congrArg (fun L : ℂ →L[ℝ] Mat r => L v) hy.fderiv
  rw [clipField,he _ _ (smoothInv hw hp) hk,derivativeInv hw hp,he _ _ ha hb,
    derivativeInv hh h,derivativeInv hk k]
  rfl

def blendField (f : ℂ → ℝ) (H K : ℂ → Mat r) (z : ℂ) := blend (f z) (H z) (K z)

theorem smoothBlend (hh : ContDiffAt ℝ 1 H z) (hk : ContDiffAt ℝ 1 K z) (hf : ContDiffAt ℝ 1 f z) :
    ContDiffAt ℝ 1 (blendField f H K) z :=
  (hf.smul hh).add ((contDiffAt_const.sub hf).smul hk)

theorem derivativeBlend (hh : ContDiffAt ℝ 1 H z) (hk : ContDiffAt ℝ 1 K z) (hf : ContDiffAt ℝ 1 f z)
    (v : ℂ) : fderiv ℝ (blendField f H K) z v =
      blendVel (f z) (fderiv ℝ f z v) (H z) (K z) (fderiv ℝ H z v) (fderiv ℝ K z v) := by
  have h := (hh.differentiableAt one_ne_zero).hasFDerivAt
  have k := (hk.differentiableAt one_ne_zero).hasFDerivAt
  have a := (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hd := (a.smul h).add ((a.const_sub 1).smul k)
  change HasFDerivAt (blendField f H K) _ z at hd
  rw [hd.fderiv]
  change f z • fderiv ℝ H z v + fderiv ℝ f z v • H z +
    ((1 - f z) • fderiv ℝ K z v + -(fderiv ℝ f z v) • K z) = _
  simp only [blendVel,blend,smul_sub,neg_smul]
  abel

end
end ZilberPink.Energy.Dirichlet
