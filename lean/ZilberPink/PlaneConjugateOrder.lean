import ZilberPink.LogDegreeOrder
import ZilberPink.LieDescentEquation

/-! Degree conditions on numerators guarantee the orders at finite points and infinity after conjugation. -/

namespace ZilberPink.Coordinates.LogDegree

open Filter Fuchsian
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {f : ℂ → ℂ} {m : ℤ}

def PoleDegree (P : Finset ℂ) (f : ℂ → ℂ) (m : ℤ) : Prop :=
  ∃ q : Polynomial ℂ, (∀ t ∉ P, q.eval t = poles P t * f t) ∧
    (q ≠ 0 → (q.natDegree:ℤ) ≤ (P.card:ℤ) - m)

theorem PoleDegree.conjugate (h : PoleDegree P f m) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (σ : ArithmeticAut) : PoleDegree P (fun t => σ (f (σ.symm t))) m := by
  obtain ⟨q,he,hd⟩ := h
  refine ⟨q.map σ.toRingHom,fun t ht => ?_,fun hn => ?_⟩
  · obtain ⟨z,rfl⟩ := σ.surjective t
    have hz : z ∉ P := by simpa using off_arithmetic hp σ.symm ht
    have hh : (q.map σ.toRingHom).eval (σ z) = σ (q.eval z) := Polynomial.eval_map_apply σ.toRingHom z
    dsimp only
    rw [hh,he z hz,map_mul,arithmetic_poles hp,σ.symm_apply_apply]
  rw [Polynomial.natDegree_map]
  exact hd (fun he => hn (by rw [he,Polynomial.map_zero]))

theorem PoleDegree.finite (h : PoleDegree P f m) {p : ℂ} (hp : p ∈ P) :
    ∃ g, AnalyticAt ℂ g p ∧ ∀ᶠ t in 𝓝[≠] p, (t-p)*f t = g t := by
  obtain ⟨q,he,_⟩ := h
  have hn := (poles_ne_zero (P.erase p) p).mpr (Finset.notMem_erase p P)
  have ha : AnalyticAt ℂ q.eval p := analyticAt_id.aeval_polynomial _
  refine ⟨_,ha.div (analyticAt_poles (P.erase p) p) hn,?_⟩
  filter_upwards [eventually_off P p] with t ht
  change (t-p)*f t = q.eval t / poles (P.erase p) t
  apply (eq_div_iff ((poles_ne_zero _ _).mpr (fun h => ht (Finset.mem_of_mem_erase h)))).mpr
  rw [he t ht,← show poles (P.erase p) t * (t-p) = poles P t from Finset.prod_erase_mul _ _ hp]
  ring

theorem PoleDegree.leading (h : PoleDegree P f m) : ∃ b, Leading f m b ∧ AnalyticAt ℂ b 0 := by
  obtain ⟨q,he,hd⟩ := h
  by_cases hn : q = 0
  · refine ⟨fun _ => 0,?_,analyticAt_const⟩
    filter_upwards [off_inv P] with t ht
    rw [mul_zero]
    exact (mul_eq_zero.mp ((he _ ht).symm.trans (by simp [hn]))).resolve_left ((poles_ne_zero _ _).mpr ht)
  let n := ((P.card:ℤ)-m-q.natDegree).toNat
  have hi : m+(n:ℤ)+q.natDegree = P.card := by have := hd hn; unfold n; omega
  let D := fun t : ℂ => ∏ p ∈ P, (1 - t*p)
  have ha : AnalyticAt ℂ D 0 := P.analyticAt_fun_prod fun _ _ =>
    analyticAt_const.sub (analyticAt_id.mul analyticAt_const)
  have hb : AnalyticAt ℂ q.reverse.eval 0 := analyticAt_id.aeval_polynomial _
  refine ⟨fun t => t^n * q.reverse.eval t / D t,?_,((analyticAt_id.pow n).mul hb).div ha (by simp [D])⟩
  filter_upwards [off_inv P,self_mem_nhdsWithin] with t ht hu
  have hv : D t = t^P.card * poles P t⁻¹ := by
    unfold D poles
    rw [← Finset.prod_const,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [mul_sub,mul_inv_cancel₀ hu]
  change _ = t^m * (t^n * q.reverse.eval t / D t)
  rw [eval_reverse q hu,he _ ht,← mul_div_assoc,← mul_assoc,← mul_assoc,
    ← zpow_natCast t n,← zpow_natCast t q.natDegree,← zpow_add₀ hu,← zpow_add₀ hu,hi,zpow_natCast,
    ← mul_assoc,← hv]
  exact (mul_div_cancel_left₀ _ (hv.trans_ne (mul_ne_zero (pow_ne_zero _ hu) ((poles_ne_zero _ _).mpr ht)))).symm

end
end ZilberPink.Coordinates.LogDegree
