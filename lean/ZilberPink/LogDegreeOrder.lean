import ZilberPink.LogDegreeInfinity
import ZilberPink.LogDegreeScalar
import ZilberPink.PlaneBundleFrame

/-!
# Degrees and residues of a form with simple finite poles
-/

namespace ZilberPink.Coordinates.LogDegree

open Filter Fuchsian
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {f r b : ℂ → ℂ} {m : ℤ}

theorem off_inv (P : Finset ℂ) : ∀ᶠ t in 𝓝[≠] (0:ℂ), t⁻¹ ∉ P := by
  obtain ⟨R,hR⟩ := off_large P
  exact (PlaneBundle.large_inv R).mono fun _ ht => hR _ ht.le

theorem Simple.numerator (h : Simple P f r) (hi : Leading f m b) (hb : AnalyticAt ℂ b 0) :
    ∃ q : Polynomial ℂ, (∀ t ∉ P, q.eval t = poles P t * f t) ∧
      (q ≠ 0 → (q.natDegree:ℤ) ≤ (P.card:ℤ) - m) := by
  obtain ⟨g,hg,he⟩ := h.cleared
  let u := fun t : ℂ => (∏ p ∈ P, (1-t*p)) * b t
  have hu : AnalyticAt ℂ u 0 := (P.analyticAt_fun_prod
    fun _ _ => analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).mul hb
  have hv : Leading g (m-P.card) u := by
    filter_upwards [hi,off_inv P,self_mem_nhdsWithin] with t ht hp hn
    have h₀ (p : ℂ) : t⁻¹-p = t⁻¹*(1-t*p) := by
      rw [mul_sub,mul_one,inv_mul_cancel_left₀ (show t ≠ 0 from hn)]
    rw [he _ hp,ht,zpow_sub₀ hn,zpow_natCast]
    unfold poles u
    simp_rw [h₀,Finset.prod_mul_distrib,Finset.prod_const,inv_pow,div_eq_mul_inv]
    ring
  obtain ⟨q,hq,hn⟩ := hv.polynomial hg hu
  refine ⟨q,fun t ht => (congrFun hq t).symm.trans (he t ht),fun hq => ?_⟩
  have := hn hq
  omega

theorem Simple.vanish (h : Simple P f r) (hi : Leading f m b) (hb : AnalyticAt ℂ b 0)
    (hm : (P.card:ℤ) < m) : (∀ t ∉ P, f t = 0) ∧ (∀ p ∈ P, r p = 0) ∧ b 0 = 0 := by
  obtain ⟨q,hq,hn⟩ := h.numerator hi hb
  have he : q = 0 := by
    by_contra hg
    have := hn hg
    omega
  have hh (t) (ht : t ∉ P) : f t = 0 := by
    have := (hq t ht).symm
    rw [he,Polynomial.eval_zero] at this
    exact (mul_eq_zero.mp this).resolve_left ((poles_ne_zero _ _).mpr ht)
  refine ⟨hh,?_,(hb.frequently_zero_iff_eventually_zero.mp ?_).self_of_nhds⟩
  · intro p hp
    obtain ⟨g,hg,hr,he⟩ := h.residue p hp
    rw [← hr]
    refine (hg.frequently_zero_iff_eventually_zero.mp ?_).self_of_nhds
    apply Eventually.frequently
    filter_upwards [he,eventually_off P p] with t ht hp
    rw [← ht,hh t hp,mul_zero]
  apply Eventually.frequently
  filter_upwards [hi,off_inv P,self_mem_nhdsWithin] with t ht hp hn
  exact (mul_eq_zero.mp (ht.symm.trans (hh _ hp))).resolve_left (zpow_ne_zero _ hn)

theorem Simple.residue_sum (h : Simple P f r) (hi : Leading f 1 b) (hb : AnalyticAt ℂ b 0) :
    b 0 = ∑ p ∈ P, r p := by
  obtain ⟨g,hg,he⟩ := h.remainder
  let u := fun t : ℂ => b t - ∑ p ∈ P, r p / (1-t*p)
  have hu : AnalyticAt ℂ u 0 := hb.sub (P.analyticAt_fun_sum fun p _ =>
    analyticAt_const.div (analyticAt_const.sub (analyticAt_id.mul analyticAt_const)) (by simp))
  have hv : Leading g 1 u := by
    filter_upwards [hi,off_inv P,self_mem_nhdsWithin] with t ht hp hn
    rw [he _ hp,ht,zpow_one]
    unfold u principal
    rw [mul_sub,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    rw [show t⁻¹-p = t⁻¹*(1-t*p) by rw [mul_sub,mul_one,inv_mul_cancel_left₀ (show t ≠ 0 from hn)],
      div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  have := (hv.zero hg hu one_pos).2
  simpa only [u,zero_mul,sub_zero,div_one,sub_eq_zero] using this

end
end ZilberPink.Coordinates.LogDegree
