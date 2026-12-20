import ZilberPink.SpinJetRegular
import ZilberPink.HiggsScalarMatrix

/-!
# Differentiating a horizontal change of frame

For a regular matrix on the punctured plane, the
arithmetic velocity is analytic and commutes with the
ordinary derivative. No continuity of the field derivation
is used. The logarithmic velocity of a gauge accounts for
the difference of the two forcing terms.
-/

namespace ZilberPink.Fuchsian.Infinitesimal

open Filter Coordinates SpinSquare PlaneVariation Matrix DiskFlow
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F G : ℂ → Mat r} (δ : ArithmeticDerivation) {t : ℂ}

theorem arithVel_analytic (h : Regular P F) (ht : t ∉ P) : AnalyticAt ℂ (arithVel δ F) t :=
  analytic_entries fun i j => (Drift.regular (n:=0) (δ:=δ) h ht i j).right

theorem arithVel_deriv (h : Regular P F) (ht : t ∉ P) :
    HasDerivAt (arithVel δ F) (arithVel δ (deriv F) t) t := by
  have hf : AnalyticAt ℂ F t := analytic_entries fun i j => (Drift.regular (n:=0) (δ:=δ) h ht i j).left
  have hg := (arithVel_analytic δ h ht).differentiableAt
  refine hg.hasDerivAt.congr_deriv ?_
  ext i j
  have he : deriv (fun u => F u i j) =ᶠ[𝓝 t] fun u => deriv F u i j :=
    hf.eventually_analyticAt.mono fun _ hu => deriv_matrix_entry hu.differentiableAt i j
  have hd := (Drift.regular (n:=2) (δ:=δ) h ht i j).derivative.value
  rw [he.self_of_nhds,he.deriv_eq,deriv_matrix_entry hg] at hd
  erw [deriv_matrix_entry (F:=deriv F) hf.deriv.differentiableAt i j] at hd
  exact eq_sub_of_add_eq hd.symm

theorem arithVel_congr (h : F =ᶠ[𝓝 t] G) : arithVel δ F t = arithVel δ G t := by
  erw [arithVel,arithVel,h.self_of_nhds,h.deriv_eq]
  rfl

theorem arithVel_sub (hf : DifferentiableAt ℂ F t) (hg : DifferentiableAt ℂ G t) :
    arithVel δ (fun u => F u - G u) t = arithVel δ F t - arithVel δ G t := by
  change δ.mat _ - _ = (δ.mat _ - _) - (δ.mat _ - _)
  erw [δ.mat_sub,(hf.hasDerivAt.fun_sub hg.hasDerivAt).deriv,smul_sub]
  abel

theorem arithVel_mul (hf : DifferentiableAt ℂ F t) (hg : DifferentiableAt ℂ G t) :
    arithVel δ (fun u => F u * G u) t = arithVel δ F t * G t + F t * arithVel δ G t := by
  change δ.mat _ - _ = (δ.mat _ - _) * _ + _ * (δ.mat _ - _)
  erw [δ.mat_mul,(hf.hasDerivAt.fun_mul hg.hasDerivAt).deriv,smul_add,
    sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm]
  abel

theorem gauge_velocity (hg : Horizontal P A B G) (hr : Regular P G) (ht : t ∉ P)
    (ha : DifferentiableAt ℂ A t) (hb : DifferentiableAt ℂ B t) (hn : (G t).det ≠ 0) :
    SolvesAt B (fun u => arithVel δ B u - G u * arithVel δ A u * (G u)⁻¹)
      (fun u => arithVel δ G u * (G u)⁻¹) t := by
  have he : deriv G =ᶠ[𝓝 t] fun z => B z * G z - G z * A z :=
    (P.finite_toSet.isClosed.isOpen_compl.eventually_mem ht).mono fun u hu => (hg u hu).deriv
  have hk := (hg t ht).differentiableAt
  have hh := arithVel_deriv δ hr ht
  rw [arithVel_congr δ he,arithVel_sub δ (hb.fun_mul hk) (hk.fun_mul ha),
    arithVel_mul δ hb hk,arithVel_mul δ hk ha] at hh
  have hu := isUnit_iff_ne_zero.mpr hn
  apply (hh.fun_mul (inverse_derivative (hg t ht) hn)).congr_deriv
  simp only [mul_sub,sub_mul,add_mul,neg_mul,mul_neg,mul_assoc,(G t).mul_nonsing_inv hu,
    (G t).nonsing_inv_mul_cancel_left _ hu,mul_one]
  abel

end
end ZilberPink.Fuchsian.Infinitesimal
