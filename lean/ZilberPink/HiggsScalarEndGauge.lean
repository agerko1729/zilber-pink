import ZilberPink.HiggsScalarResidue
import ZilberPink.HiggsScalarParameter
import ZilberPink.PlaneVariationFuchsian

/-!
# The meromorphic comparison with the nilpotent ramified lattice
-/

namespace ZilberPink.ArithmeticDerivation

open Coordinates Matrix Filter Fuchsian PlaneVariation HodgeMinors AffineLine DiskFlow
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
local notation "l" => 𝓝[≠] (0:ℂ)

variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r}
    (F : Global V (line_curve P)) (q : Pole P) (c : ℂ)

def pull (s : ℂ → ℂ) (A : ℂ → Mat r) (t : ℂ) := deriv s t • A (s t)

theorem pull_between {s : ℂ → ℂ} {A B G : ℂ → Mat r} {t : ℂ} (hs : DifferentiableAt ℂ s t)
    (h : Between A B G (s t)) : Between (pull s A) (pull s B) (G ∘ s) t := by
  apply (h.scomp t hs.hasDerivAt).congr_deriv
  simp only [pull,Function.comp_apply,smul_sub,smul_mul_assoc,mul_smul_comm]

theorem mero_inverse {G : ℂ → Mat r} (h : MeromorphicAt G 0) :
    MeromorphicAt (fun t => (G t)⁻¹) 0 := by
  apply meromorphic_entries
  apply PlaneBundle.mero_inv
  intro i j
  obtain ⟨n,hn⟩ := h
  exact ⟨n,LogDegree.analytic_entry hn i j⟩

private theorem mero_gauge : MeromorphicAt (F.gauge (.inr q) ∘ q.back) 0 := by
  cases q with
  | none => exact F.residue_infinity.mero
  | some p =>
    have hh : p.val ∈ V.logChart P (line P) (.inr (some p)) := Pole.center p.property
    exact ((frobenius_analytic (F.gauge_analytic hh)).comp_of_eq
      (analyticAt_const.add analyticAt_id) (add_zero p.val)).meromorphicAt

local notation "E" => V.endBasis (line_curve P) q
local notation "D" => Variation.LogPuncture.D (Variation.EndBasis.G E)
local notation "s" => param q (Residue.Data.m D)

def endGauge (t : ℂ) : Mat r := ((D).P (c*t))⁻¹ * F.gauge (.inr q) (s t)

theorem mero_endGauge : MeromorphicAt (endGauge F q c) 0 := by
  have he : AnalyticAt ℂ (fun t => (D).P (c*t)) 0 :=
    (frobenius_analytic ((D).analytic_P _)).comp (analyticAt_const.fun_mul analyticAt_id)
  exact meromorphic_product (mero_inverse he.meromorphicAt) (mero_power (mero_gauge F q) (D).pos)

theorem endGauge_between (hc : c ≠ 0) :
    ∀ᶠ t in l, (endGauge F q c t).det ≠ 0 ∧ Between (pull s F.connection) (nilResidue D) (endGauge F q c) t := by
  filter_upwards [self_mem_nhdsWithin,param_near q (D).pos] with t ht hu
  have he : Between (pull s F.connection) (scaledResidue D) (F.gauge (.inr q) ∘ s) t := by
    apply ((F.gauge_equation hu.1 hu.2).scomp t (param_deriv q ht (D).m).differentiableAt.hasDerivAt).congr_deriv
    simp only [Function.comp_apply,pull,smul_sub,smul_mul_assoc,mul_smul_comm,smul_smul,param_rate q (D).pos ht,scaledResidue]
  have hd := (D).P_det (mul_ne_zero hc ht)
  refine ⟨?_,FilteredLine.between_mul (inverse_between (derivative_cyclic D c ht) hd) he⟩
  rw [endGauge,det_mul]
  exact mul_ne_zero ((Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hd)).ne_zero) (F.gauge_det (i := .inr q) hu.1)

theorem place_eq (hc : q.scale * c^(D).m = 1) (t : ℂ) : (E).place (c*t) = s t := by
  rw [Variation.EndBasis.place,mul_pow,← mul_assoc,hc,one_mul]
  rfl

theorem endGauge_eq (hc : q.scale * c^(D).m = 1) (t : ℂ) :
    endGauge F q c t = ((E).ramified (c*t))⁻¹ * F.F (s t) := by
  rw [Variation.EndBasis.ramified,place_eq q c hc t,Matrix.mul_inv_rev,mul_assoc]
  rfl

end
end ZilberPink.ArithmeticDerivation
