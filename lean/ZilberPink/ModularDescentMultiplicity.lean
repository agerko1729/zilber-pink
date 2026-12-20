import ZilberPink.ModularDescentRamification
import ZilberPink.LegendreReciprocalIdentity
import Mathlib.Analysis.Analytic.Order

/-!
# Ramification at elliptic values

In a local Legendre coordinate, a zero above zero has
order at least three and a zero above 1728 at least two.
-/

namespace ZilberPink.Legendre.ModularDescent

open Filter Polynomial
open scoped Topology
noncomputable section

variable {p q : Polynomial ℂ} {z : ℂ}

theorem root_order (hp : p ≠ 0) : analyticOrderAt p.eval z = p.rootMultiplicity z := by
  have ha : AnalyticAt ℂ p.eval z := analyticAt_id.aeval_polynomial p
  obtain ⟨q,hq,hn⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp z
  refine ha.analyticOrderAt_eq_natCast.mpr ⟨q.eval,analyticAt_id.aeval_polynomial q,
    fun h => hn (dvd_iff_isRoot.mpr h),.of_forall fun t => ?_⟩
  conv_lhs => rw [hq,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
  rfl

theorem root_power (hp : p ≠ 0) (k : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f z)
    (hg : AnalyticAt ℂ g z) (hn : g z ≠ 0) (he : p.eval =ᶠ[𝓝 z] f^k * g) (hz : p.eval z = 0) :
    k ≤ p.rootMultiplicity z := by
  have h : f z = 0 := by
    by_contra h
    exact mul_ne_zero (pow_ne_zero k h) hn (he.self_of_nhds.symm.trans hz)
  have hu : 1 ≤ analyticOrderAt f z := ENat.one_le_iff_ne_zero.mpr (hf.analyticOrderAt_ne_zero.mpr h)
  apply ENat.coe_le_coe.mp
  rw [← root_order hp,analyticOrderAt_congr he,analyticOrderAt_mul (hf.pow k) hg,
    analyticOrderAt_pow hf,hg.analyticOrderAt_eq_zero.mpr hn,add_zero]
  simpa only [nsmul_eq_mul,mul_one] using mul_le_mul' (le_refl (k : ℕ∞)) hu

theorem multiplicities {g u : ℂ → ℂ} (hg : AnalyticAt ℂ g z) (h₀ : g z ≠ 0) (h₁ : g z ≠ 1)
    (hu : AnalyticAt ℂ u z) (hn : u z ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (he : ∀ᶠ t in 𝓝 z, p.eval t = jInvariant (g t)*u t ∧ q.eval t = (jInvariant (g t)-1728)*u t) :
    (p.eval z = 0 → 3 ≤ p.rootMultiplicity z ∧ q.eval z ≠ 0) ∧
      (q.eval z = 0 → 2 ≤ q.rootMultiplicity z) := by
  let a := fun t => 1-g t+g t^2
  let b := fun t => (g t+1)*(g t-2)*(2*g t-1)
  let v := fun t => u t / (g t^2*(1-g t)^2)
  have ha : AnalyticAt ℂ a z := (analyticAt_const.sub hg).add (hg.pow _)
  have hb : AnalyticAt ℂ b z :=
    ((hg.add analyticAt_const).mul (hg.sub analyticAt_const)).mul ((analyticAt_const.mul hg).sub analyticAt_const)
  have hd : g z^2*(1-g z)^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ h₀) (pow_ne_zero _ (sub_ne_zero.mpr h₁.symm))
  have hv : AnalyticAt ℂ v z := hu.div ((hg.pow _).mul ((analyticAt_const.sub hg).pow _)) hd
  have hv' : v z ≠ 0 := div_ne_zero hn hd
  constructor
  · intro h
    have hh : p.eval =ᶠ[𝓝 z] a^3 * (fun t => 256*v t) := by
      filter_upwards [he] with t ht
      rw [ht.1]
      simp only [Pi.mul_apply,Pi.pow_apply,jInvariant,a,v,div_eq_mul_inv]
      ring
    refine ⟨root_power hp 3 ha (analyticAt_const.mul hv) (mul_ne_zero (by norm_num) hv') hh h,?_⟩
    have h' := ((mul_eq_zero.mp (he.self_of_nhds.1.symm.trans h)).resolve_right hn)
    rw [he.self_of_nhds.2,h']
    exact mul_ne_zero (by norm_num) hn
  have hh : q.eval =ᶠ[𝓝 z] b^2 * (fun t => 64*v t) := by
    filter_upwards [he,hg.continuousAt.eventually_ne h₀,hg.continuousAt.eventually_ne h₁] with t ht h₀' h₁'
    rw [ht.2,Reciprocal.j_sub _ h₀' h₁']
    simp only [Pi.mul_apply,Pi.pow_apply,b,v,div_eq_mul_inv]
    ring
  exact root_power hq 2 hb (analyticAt_const.mul hv) (mul_ne_zero (by norm_num) hv') hh

end
end ZilberPink.Legendre.ModularDescent
