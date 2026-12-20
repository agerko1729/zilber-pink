import ZilberPink.PlaneVariationResidue
import ZilberPink.EAInverse
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# Residues in holomorphic local frames
-/

namespace ZilberPink.Coordinates.LogDegree

open Filter Matrix PlaneVariation Fuchsian
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {p : ℂ} {A K : ℂ → Mat r} {L : Mat r}

def entry (i j : Fin r) : Mat r →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun M => M i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem analytic_entry (ha : AnalyticAt ℂ K p) (i j) : AnalyticAt ℂ (fun t => K t i j) p :=
  ((entry i j).analyticAt _).comp ha

theorem analytic_inverse (ha : AnalyticAt ℂ K p) (hn : (K p).det ≠ 0) :
    AnalyticAt ℂ (fun t => (K t)⁻¹) p := by
  apply frobenius_analytic
  open scoped Matrix.Norms.Elementwise in
    exact (analytic_inv_frame_at hn).comp (analyticAt_pi_iff.mpr fun i =>
      analyticAt_pi_iff.mpr fun j => analytic_entry ha i j)

def transport (K : ℂ → Mat r) (L : Mat r) (p z : ℂ) : Mat r :=
  (K z)⁻¹ * (L * K z - (z-p) • deriv K z)

theorem analytic_transport (ha : AnalyticAt ℂ K p) (hn : (K p).det ≠ 0) :
    AnalyticAt ℂ (transport K L p) p :=
  (analytic_inverse ha hn).fun_mul ((analyticAt_const.fun_mul ha).sub
    ((analyticAt_id.sub analyticAt_const).fun_smul ha.deriv))

theorem transport_center (K : ℂ → Mat r) (L : Mat r) (p : ℂ) :
    transport K L p p = (K p)⁻¹ * L * K p := by simp [transport,mul_assoc]

theorem finite_gauge (h : ResidueFrame A p K L) :
    ∀ᶠ t in 𝓝[≠] p, (t-p) • A t = transport K L p t := by
  filter_upwards [h.eqn,self_mem_nhdsWithin] with t ht hn
  have hd : deriv K t = ((t-p)⁻¹ • L) * K t - K t * A t := ht.2.deriv
  rw [transport,hd,smul_sub,smul_mul_assoc,smul_smul,
    mul_inv_cancel₀ (sub_ne_zero.mpr hn),one_smul,sub_sub_cancel,mul_smul_comm,
    nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr ht.1)]

def scale (a : Fin r → ℤ) (z : ℂ) : Mat r := diagonal (fun i => z ^ (a i))

def indices (a : Fin r → ℤ) : Mat r := diagonal (fun i => (a i:ℂ))

theorem deriv_scale (a : Fin r → ℤ) {t : ℂ} (ht : t ≠ 0) :
    HasDerivAt (scale a) (t⁻¹ • (indices a * scale a t)) t := by
  let D := LinearMap.toContinuousLinearMap (diagonalLinearMap (Fin r) ℂ ℂ)
  have h : HasDerivAt (fun z : ℂ => fun i => z ^ (a i)) (fun i => (a i:ℂ) * t^(a i-1)) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_zpow (a i) t (.inl ht)
  apply (D.hasFDerivAt.comp_hasDerivAt t h).congr_deriv
  change diagonal _ = _
  rw [indices,scale,diagonal_mul_diagonal,← diagonal_smul]
  congr 1
  ext i
  simp only [Pi.smul_apply,smul_eq_mul,zpow_sub₀ ht,zpow_one,div_eq_mul_inv]
  ring

end
end ZilberPink.Coordinates.LogDegree
