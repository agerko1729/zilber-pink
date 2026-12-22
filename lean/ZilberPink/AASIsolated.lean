import ZilberPink.DampedMaximum
import ZilberPink.LeviBarrier

/-!
# Dimension bound for an isolated holomorphic fiber
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

/-- An isolated central fiber forces full column rank arbitrarily close to the center. -/
theorem injective_near_isolated_fiber {d k : ℕ} {F : Vec d → Vec k} (ha : AnalyticAt ℂ F 0)
    (hi : ∀ᶠ t in 𝓝 0, F t = F 0 → t = 0) :
    ∃ᶠ t in 𝓝 0, Function.Injective (fderiv ℂ F t) := by
  intro hn
  obtain ⟨K,hK,hsub,hc⟩ := LocallyCompactSpace.local_compact_nhds (0 : Vec d)
    _ (ha.eventually_analyticAt.and (hi.and hn))
  let f := fun t => sqLength (F t - F 0)
  have hf : ContinuousOn f K := fun y hy =>
    (continuous_sqLength.continuousAt.comp ((hsub hy).1.continuousAt.sub continuousAt_const)).continuousWithinAt
  have hpos (y) (hy : y ∈ K) (hne : y ≠ 0) : 0 < f y :=
    sqLength_pos (sub_ne_zero.mpr (fun he => hne ((hsub hy).2.1 he)))
  obtain ⟨c,hc',he⟩ := exists_energy_gap hc isOpen_interior (mem_interior_iff_mem_nhds.mpr hK) hf hpos
  let b := fun y : Vec d => Real.exp (sqLength y)
  have hb : Continuous b := Real.continuous_exp.comp continuous_sqLength
  have h₀ : f 0 < c := by simpa only [f,sub_self,sqLength_zero] using hc'
  obtain ⟨ε,hε,y,hy,hi',_,hm⟩ :=
    exists_damped_max hc hf hb.continuousOn he (mem_of_mem_nhds hK) h₀ (Real.exp_pos _)
  let A := fun t => y + t
  let G := fun t => F (A t) - F 0
  have hA : AnalyticAt ℂ A 0 := analyticAt_const.add analyticAt_id
  have hG : AnalyticAt ℂ G 0 := ((hsub hy).1.comp_of_eq hA (add_zero y)).fun_sub analyticAt_const
  have hd : HasFDerivAt A (ContinuousLinearMap.id ℂ (Vec d)) 0 :=
    (hasFDerivAt_id (𝕜 := ℂ) (0 : Vec d)).const_add y
  have hI : Function.Injective (fderiv ℂ A 0) := by
    rw [hd.fderiv]
    exact Function.injective_id
  have hj : Function.Injective (fderiv ℂ G 0) := by
    apply injective_of_leviMax (g := fun _ => 1) hG hA analyticAt_const hI one_ne_zero hε
    have ht : Tendsto A (𝓝 0) (𝓝 y) := by simpa only [A,add_zero] using hA.continuousAt.tendsto
    filter_upwards [ht.eventually (mem_interior_iff_mem_nhds.mp hi')] with t ht
    simpa only [G,b,A,f,add_zero,norm_one,one_mul,← Real.exp_add,neg_mul,sub_eq_add_neg] using hm ht
  have hd' : HasFDerivAt F (fderiv ℂ F y) (A 0) := by
    rw [show A 0 = y from add_zero y]
    exact (hsub hy).1.differentiableAt.hasFDerivAt
  have hder := (hd'.comp 0 hd).sub_const (F 0)
  have heq : fderiv ℂ G 0 = fderiv ℂ F y := hder.fderiv
  rw [heq] at hj
  exact (hsub hy).2.2 hj

theorem dim_le_of_isolated_fiber {d k : ℕ} {F : Vec d → Vec k} (ha : AnalyticAt ℂ F 0)
    (hi : ∀ᶠ t in 𝓝 0, F t = F 0 → t = 0) : d ≤ k := by
  obtain ⟨x,hx⟩ := (injective_near_isolated_fiber ha hi).exists
  simpa using LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℂ F x).toLinearMap) hx

end ZilberPink.Coordinates
