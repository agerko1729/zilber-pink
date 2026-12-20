import ZilberPink.PhysicalIndexDifferential
import ZilberPink.PhysicalIndexSimilarity

/-!
# Local similarity for a conjugate of a normalized system

The boundary operator uses unscaled numerator values
at the finite poles and the leading coefficients in
the split frame at infinity.
-/

namespace ZilberPink.Fuchsian.Physical

open Matrix Coordinates PlaneFlag Infinitesimal Filter LogDegree FilteredLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {d : Fin r → ℤ} {A : ℂ → Mat r} {N : PolMat r}

theorem finite_numerator (h : Clears P 1 N A) {t : ℂ} (ht : t ∈ P) {B : ℂ → Mat r}
    (hb : AnalyticAt ℂ B t) (he : ∀ᶠ z in 𝓝[≠] t, (z-t) • A z = B z) :
    evaluate N t = poles (P.erase t) t • B t := by
  have hf : ∀ᶠ z in 𝓝 t, evaluate N z = poles (P.erase t) z • B z := by
    apply ((PlaneVariation.frobenius_analytic (analytic_evaluate N t)).frequently_eq_iff_eventually_eq
      ((analyticAt_poles _ t).smul hb)).mp
    apply Eventually.frequently
    filter_upwards [he,eventually_off P t] with z hz hn
    change evaluate N z = poles (P.erase t) z • B z
    rw [h z hn,pow_one,← hz,smul_smul,show poles (P.erase t) z * (z-t) = poles P z from
      Finset.prod_erase_mul _ _ ht]
  exact hf.self_of_nhds

theorem finite_residue (h : Clears P 1 N A) {t : ℂ} (ht : t ∈ P) (ha : NormalAt A t) :
    ∃ U, UnitSpectrum U ∧ evaluate N t = poles (P.erase t) t • U := by
  obtain ⟨B,hb,hu,he⟩ := ha
  exact ⟨B t,hu,finite_numerator h ht hb he⟩

private theorem natural_top {q : Polynomial ℂ} {m : ℤ} {f b : ℂ → ℂ}
    (he : ∀ t ∉ P, q.eval t = poles P t * f t) (hd : q ≠ 0 → (q.natDegree:ℤ) ≤ (P.card:ℤ)-m)
    (hb : AnalyticAt ℂ b 0) (hg : Leading f m b) :
    b 0 = q.coeff ((P.card:ℤ)-m).toNat := by
  by_cases hn : q = 0
  · rw [hn,Polynomial.coeff_zero]
    apply (hb.frequently_zero_iff_eventually_zero.mp ?_).self_of_nhds
    apply Eventually.frequently
    filter_upwards [hg,off_inv P,self_mem_nhdsWithin] with t ht hp hu
    have hh := he _ hp
    rw [ht,hn,Polynomial.eval_zero,← mul_assoc] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (mul_ne_zero ((poles_ne_zero P _).mpr hp) (zpow_ne_zero _ hu))
  let s := ((P.card:ℤ)-m-q.natDegree).toNat
  have hi : m+(s:ℤ)+q.natDegree = P.card := by have := hd hn; unfold s; omega
  let p := polePolynomial P
  have hp : p.natDegree = P.card := by simp [p,polePolynomial]
  have ha : AnalyticAt ℂ p.reverse.eval 0 := analyticAt_id.aeval_polynomial _
  have hq : AnalyticAt ℂ q.reverse.eval 0 := analyticAt_id.aeval_polynomial _
  have ht : ∀ᶠ t in 𝓝 (0:ℂ), p.reverse.eval t * b t = t^s * q.reverse.eval t := by
    apply ((ha.mul hb).frequently_eq_iff_eventually_eq ((analyticAt_id.pow s).mul hq)).mp
    apply Eventually.frequently
    filter_upwards [hg,off_inv P,self_mem_nhdsWithin] with t h hz hu
    change p.reverse.eval t * b t = t^s * q.reverse.eval t
    rw [eval_reverse _ hu,eval_reverse _ hu,hp,eval_polePolynomial,he _ hz,h,
      ← zpow_natCast t P.card,← hi,zpow_add₀ hu,zpow_add₀ hu,zpow_natCast,zpow_natCast]
    ring
  have h₀ := ht.self_of_nhds
  have hc : p.reverse.eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_reverse,Polynomial.leadingCoeff,hp]
    exact top_poles P
  rw [hc,one_mul,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_reverse] at h₀
  by_cases hz : s = 0
  · rw [hz,pow_zero,one_mul] at h₀
    rwa [show ((P.card:ℤ)-m).toNat = q.natDegree by omega]
  rw [zero_pow hz,zero_mul] at h₀
  rwa [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

theorem infinity_numerator (h : Clears P 1 N A) (hn : Profile d (P.card-1) N) {B : ℂ → Mat r}
    (hb : AnalyticAt ℂ B 0) (he : ∀ i j, Leading (fun t => A t i j) (1+d j-d i) (fun t => B t i j)) :
    B 0 = top d (P.card-1) N := by
  ext i j
  have hk : ∀ z ∉ P, (N i j).eval z = poles P z * A z i j := by
    intro z hz
    change evaluate N z i j = _
    rw [h z hz,pow_one]
    rfl
  have hf := natural_top hk (m := 1+d j-d i) (fun h => by have := hn i j h; omega)
    (LogDegree.analytic_entry hb i j) (he i j)
  rwa [show (P.card:ℤ)-(1+d j-d i) = P.card-1+d i-d j by omega] at hf

theorem infinity_residue (h : Clears P 1 N A) (hn : Profile d (P.card-1) N) (ha : NormalSplit P A d) :
    UnitSpectrum (indices d - top d (P.card-1) N) := by
  obtain ⟨B,hb,hu,he⟩ := ha.endValue
  rwa [← infinity_numerator h hn hb he]

end
end ZilberPink.Fuchsian.Physical
