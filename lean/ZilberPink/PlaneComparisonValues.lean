import ZilberPink.PlaneConjugateOrder

/-!
# Conjugating leading coefficients of rational functions

Pole values are computed from the polynomial numerator.
No compatibility of field automorphisms with limits is
required.
-/

namespace ZilberPink.Coordinates.LogDegree

open Filter Fuchsian
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {q : Polynomial ℂ} {f b : ℂ → ℂ} {p : ℂ} {m : ℤ}

private theorem eval_conjugate (he : ∀ t ∉ P, q.eval t = poles P t * f t)
    (hP : ∀ z ∈ P, IsAlgebraic ℚ z) (σ : ArithmeticAut) :
    ∀ t ∉ P, (q.map σ.toRingHom).eval t = poles P t * σ (f (σ.symm t)) := by
  intro t ht
  obtain ⟨z,rfl⟩ := σ.surjective t
  have hz : z ∉ P := by simpa using off_arithmetic hP σ.symm ht
  have hh : (q.map σ.toRingHom).eval (σ z) = σ (q.eval z) := Polynomial.eval_map_apply σ.toRingHom z
  rw [hh,he z hz,map_mul,arithmetic_poles hP,σ.symm_apply_apply]

private theorem finite_value (he : ∀ t ∉ P, q.eval t = poles P t * f t)
    (hp : p ∈ P) (hb : AnalyticAt ℂ b p) (hg : ∀ᶠ t in 𝓝[≠] p, (t-p)*f t = b t) :
    q.eval p = poles (P.erase p) p * b p := by
  have ha : AnalyticAt ℂ q.eval p := analyticAt_id.aeval_polynomial _
  have hh : ∀ᶠ t in 𝓝 p, q.eval t = poles (P.erase p) t * b t := by
    apply (ha.frequently_eq_iff_eventually_eq ((analyticAt_poles _ p).mul hb)).mp
    apply Eventually.frequently
    filter_upwards [hg,eventually_off P p] with t ht hn
    change q.eval t = poles (P.erase p) t * b t
    rw [he t hn,← ht,← mul_assoc,show poles (P.erase p) t * (t-p) = poles P t from
      Finset.prod_erase_mul _ _ hp]
  exact hh.self_of_nhds

theorem PoleDegree.conjugate_finite (h : PoleDegree P f m) (hP : ∀ z ∈ P, IsAlgebraic ℚ z)
    (σ : ArithmeticAut) (hp : p ∈ P) (hb : AnalyticAt ℂ b p)
    (hg : ∀ᶠ t in 𝓝[≠] p, (t-p)*f t = b t) :
    ∃ c : ℂ → ℂ, AnalyticAt ℂ c p ∧ c p = σ (b p) ∧
      ∀ᶠ t in 𝓝[≠] p, (t-p)*σ (f (σ.symm t)) = c t := by
  obtain ⟨c,hc,hu⟩ := (h.conjugate hP σ).finite hp
  refine ⟨c,hc,?_,hu⟩
  obtain ⟨q,he,_⟩ := h
  have hk := finite_value (eval_conjugate he hP σ) hp hc hu
  have hz := finite_value he hp hb hg
  have hh : (q.map σ.toRingHom).eval (σ p) = σ (q.eval p) := Polynomial.eval_map_apply σ.toRingHom p
  rw [hz,map_mul,arithmetic_poles (fun z hz => hP z (Finset.mem_of_mem_erase hz)),σ.fix (hP p hp),hk] at hh
  exact mul_left_cancel₀ ((poles_ne_zero _ _).mpr (Finset.notMem_erase _ _)) hh

private theorem infinite_value (he : ∀ t ∉ P, q.eval t = poles P t * f t)
    (hd : q ≠ 0 → (q.natDegree:ℤ) ≤ (P.card:ℤ) - m)
    (hb : AnalyticAt ℂ b 0) (hg : Leading f m b) :
    b 0 = if (q.natDegree:ℤ) = (P.card:ℤ)-m then q.leadingCoeff else 0 := by
  by_cases hn : q = 0
  · rw [hn,Polynomial.leadingCoeff_zero,ite_self]
    apply (hb.frequently_zero_iff_eventually_zero.mp ?_).self_of_nhds
    apply Eventually.frequently
    filter_upwards [hg,off_inv P,self_mem_nhdsWithin] with t ht hp hu
    have hh := he _ hp
    rw [ht,hn,Polynomial.eval_zero,← mul_assoc] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (mul_ne_zero ((poles_ne_zero _ _).mpr hp) (zpow_ne_zero _ hu))
  let n := ((P.card:ℤ)-m-q.natDegree).toNat
  have hi : m+(n:ℤ)+q.natDegree = P.card := by have := hd hn; unfold n; omega
  let D := fun t : ℂ => ∏ p ∈ P, (1-t*p)
  have ha : AnalyticAt ℂ D 0 := P.analyticAt_fun_prod fun _ _ =>
    analyticAt_const.sub (analyticAt_id.mul analyticAt_const)
  have hh : AnalyticAt ℂ q.reverse.eval 0 := analyticAt_id.aeval_polynomial _
  have ht : ∀ᶠ t in 𝓝 (0:ℂ), D t * b t = t^n * q.reverse.eval t := by
    apply ((ha.mul hb).frequently_eq_iff_eventually_eq ((analyticAt_id.pow n).mul hh)).mp
    apply Eventually.frequently
    filter_upwards [hg,off_inv P,self_mem_nhdsWithin] with t h hp hu
    have hv : D t = t^P.card * poles P t⁻¹ := by
      unfold D poles
      rw [← Finset.prod_const,← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [mul_sub,mul_inv_cancel₀ hu]
    change D t * b t = t^n * q.reverse.eval t
    rw [eval_reverse _ hu,he _ hp,h,hv,← zpow_natCast t P.card,← hi,zpow_add₀ hu,zpow_add₀ hu,
      zpow_natCast,zpow_natCast]
    ring
  have h₀ := ht.self_of_nhds
  rw [show D 0 = 1 by simp [D],one_mul,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_reverse] at h₀
  rw [h₀]
  split
  · rw [show n = 0 by omega,pow_zero,one_mul]
  rw [zero_pow (show n ≠ 0 by omega),zero_mul]

theorem PoleDegree.conjugate_leading (h : PoleDegree P f m) (hP : ∀ z ∈ P, IsAlgebraic ℚ z)
    (σ : ArithmeticAut) (hb : AnalyticAt ℂ b 0) (hg : Leading f m b) :
    ∃ c : ℂ → ℂ, AnalyticAt ℂ c 0 ∧ c 0 = σ (b 0) ∧ Leading (fun t => σ (f (σ.symm t))) m c := by
  obtain ⟨c,hu,hc⟩ := (h.conjugate hP σ).leading
  refine ⟨c,hc,?_,hu⟩
  obtain ⟨q,he,hd⟩ := h
  have hd' : q.map σ.toRingHom ≠ 0 → ((q.map σ.toRingHom).natDegree:ℤ) ≤ (P.card:ℤ) - m := by
    intro hn
    rw [Polynomial.natDegree_map]
    exact hd (fun h => hn (by rw [h,Polynomial.map_zero]))
  rw [infinite_value he hd hb hg,infinite_value (eval_conjugate he hP σ) hd' hc hu,Polynomial.natDegree_map]
  split <;> simp

end
end ZilberPink.Coordinates.LogDegree
