import ZilberPink.HiggsScalarLocal
import ZilberPink.HiggsScalarLogarithm
import ZilberPink.InfinitesimalExtension

/-!
# Infinitesimal comparison with a normalized logarithmic system

At algebraic parameter values only, the comparison is
given by the logarithmic field derivative of a rational
change of frame. It extends holomorphically.
-/

namespace ZilberPink.ArithmeticDerivation

open Coordinates Matrix Filter Fuchsian LogDegree Infinitesimal DiskFlow
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

local notation "l" => 𝓝[≠] (0:ℂ)

variable {r : ℕ} {A B F : ℂ → Mat r} (δ : ArithmeticDerivation)

theorem rational_target (hF : RationalMatrix F) (hB : RationalMatrix B)
    (he : ∀ᶠ t in l, (F t).det ≠ 0 ∧ Between B A F t) : RationalMatrix A := by
  have hi := hF.inv (he.mono fun _ ht => ht.1)
  apply ((hF.deriv.add (hF.mul hB)).mul hi).congr
  filter_upwards [he] with t ht
  change A t = (deriv F t + F t * B t) * (F t)⁻¹
  have hv : deriv F t = A t * F t - F t * B t := ht.2.deriv
  simp only [hv,sub_add_cancel,mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht.1),mul_one]

theorem regular_logarithm (hF : RationalMatrix F) (hB : RationalMatrix B)
    (he : ∀ᶠ t in l, (F t).det ≠ 0 ∧ Between B A F t)
    (hb : ∀ᶠ t in l, IsAlgebraic ℚ t → δ.mat (B t) = 0) (hA : NormalAt A 0) :
    ∃ K : ℂ → Mat r, AnalyticAt ℂ K 0 ∧ ∀ᶠ t in l, IsAlgebraic ℚ t → K t = δ.logMatrix (F t) := by
  obtain ⟨U,hU,hS,hu⟩ := hA
  simp only [sub_zero] at hu
  have hr : RationalMatrix U := (RationalMatrix.smul Rational.identity (rational_target hF hB he)).congr (hu.mono fun _ ht => ht.symm)
  obtain ⟨V,_,hv⟩ := hr.first δ
  obtain ⟨W,hW,hw⟩ := hr.analytic_variation hU (hv.mono fun _ h => h.eval) (hv.mono fun _ h => h.variation.continuousAt)
  obtain ⟨G,_,hg⟩ := hF.first δ
  let R := ratio F G
  have ha : ∀ᶠ t in l, AnalyticAt ℂ R t := by
    have hh := ((hg.and he).mono fun _ h => h.1.ratio_smooth h.2.1)
    exact (Rational.near hh).mono fun _ ht => Complex.analyticAt_iff_eventually_differentiableAt.mpr ht
  have hc : ∀ᶠ t in l, IsAlgebraic ℚ t → t • deriv R t = U t * R t - R t * U t + W t := by
    filter_upwards [he,hb,hu,hv,hw,hg] with t ht hb hu hv hw hg h
    have hd := hg.ratio_deriv h ht.2 (hb h) ht.1
    change deriv R t = A t * R t - R t * A t + δ.mat (A t) at hd
    rw [hd,hw,← hv.eval h,← hu,mat_smul _ h,smul_mul_assoc,mul_smul_comm,smul_add,smul_sub]
  have hh : LocalEquation 0 0 U W R := by
    filter_upwards [Rational.near hc,ha,hU.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hW.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with t ht ha hU hW
    refine ⟨ha.differentiableAt,?_⟩
    simp only [sub_zero,Nat.cast_zero,zero_smul,zero_add]
    exact eq_of_dense (analyticAt_id.fun_smul ha.deriv).continuousAt
      (((hU.fun_mul ha).sub (ha.fun_mul hU)).add hW).continuousAt ht
  obtain ⟨K,hK,hk⟩ := hh.removable hU hS hW
  exact ⟨K,hK,(hk.and hg).mono fun _ ht h => ht.1.trans (ht.2.ratio_eq h)⟩

end
end ZilberPink.ArithmeticDerivation
