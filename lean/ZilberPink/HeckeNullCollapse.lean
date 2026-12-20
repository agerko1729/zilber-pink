import ZilberPink.HeckeNullContinue

/-!
# Degenerating fractional maps

Put the pole close to one input point. The other three
outputs approach a common value, while the fourth has
a separately chosen limit.
-/

namespace ZilberPink.Legendre.HeckeNull

open Set Function Filter
open scoped Topology
noncomputable section
variable {U V : Set ℂ} {f g : ℂ × ℂ → ℂ}

theorem Condition.collapse (h : Condition U V f g) (hv : IsOpen V)
    (hf : AnalyticOnNhd ℂ f (U ×ˢ V)) (hg : AnalyticOnNhd ℂ g (U ×ˢ V)) {x : Quad} (hx : ∀ i, x i ∈ U)
    (hne : ∀ i, i ≠ 3 → x i ≠ x 3) {a b : ℂ} (ha : a ∈ V) (hb : b ∈ V) :
    cross (fun i => f (x i,if i = 3 then b else a)) (fun i => g (x i,if i = 3 then b else a)) = 0 := by
  let u := x 3
  let y (i : Fin 4) (t : ℂ) := if i = 3 then b+t else a+t*(b-a+t)/(x i-u+t)
  let M : ℂ → Quad := fun t => ![a,a*(t-u)+t*(b-a+t),1,t-u]
  have h₀ (i) : y i 0 = if i = 3 then b else a := by simp [y]
  have hV (i) : y i 0 ∈ V := by rw [h₀];split <;> assumption
  have hy (i) : AnalyticAt ℂ (y i) 0 := by
    by_cases hi : i = 3
    · simp only [y,if_pos hi]
      exact analyticAt_const.add analyticAt_id
    have hn : x i - u + 0 ≠ 0 := by simpa using sub_ne_zero.mpr (hne i hi)
    simp only [y,if_neg hi]
    exact analyticAt_const.add ((analyticAt_id.mul (analyticAt_const.add analyticAt_id)).div (analyticAt_const.add analyticAt_id) hn)
  have hm : ∀ᶠ t in 𝓝[≠] (0 : ℂ), det (M t) ≠ 0 := by
    have hh : ∀ᶠ t in 𝓝[≠] (0 : ℂ), b-a+t ≠ 0 := by
      by_cases he : b = a
      · simpa only [he,sub_self,zero_add] using (show ∀ᶠ t in 𝓝[≠] (0:ℂ), t ≠ 0 from self_mem_nhdsWithin)
      exact ((show Continuous (fun t : ℂ => b-a+t) by fun_prop).continuousAt.eventually_ne
        (by simpa using sub_ne_zero.mpr he)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hh,self_mem_nhdsWithin] with t ht ht'
    have hd : det (M t) = -(t*(b-a+t)) := by simp [det,M]
    rw [hd]
    exact neg_ne_zero.mpr (mul_ne_zero ht' ht)
  have hl (i) : ∀ᶠ t in 𝓝 (0:ℂ), Relates (M t) (x i) (y i t) := by
    by_cases hi : i = 3
    · subst i
      exact .of_forall fun t => by simp [Relates,denom,M,y,u];ring
    have hc : Continuous (fun t : ℂ => x i-u+t) := by fun_prop
    filter_upwards [hc.continuousAt.eventually_ne (show x i-u+0 ≠ 0 by simpa using sub_ne_zero.mpr (hne i hi))] with t ht
    change y i t * (1 * x i + (t-u)) = a * x i + (a*(t-u)+t*(b-a+t))
    dsimp only [y]
    rw [show 1 * x i + (t-u) = x i-u+t by ring,if_neg hi,add_mul,div_mul_cancel₀ _ ht]
    ring
  let F := fun t => cross (fun i => f (x i,y i t)) (fun i => g (x i,y i t))
  have hk : AnalyticAt ℂ F 0 := cross_analytic
    (fun i => (hf _ ⟨hx i,hV i⟩).comp (analyticAt_const.prod (hy i)))
    (fun i => (hg _ ⟨hx i,hV i⟩).comp (analyticAt_const.prod (hy i)))
  have he : ∀ᶠ t in 𝓝[≠] (0:ℂ), F t = 0 := by
    have hs := eventually_all.mpr fun i => ((hy i).continuousAt.eventually (hv.mem_nhds (hV i))).and (hl i)
    filter_upwards [hm,hs.filter_mono nhdsWithin_le_nhds] with t ht hs
    exact h x _ _ hx (fun i => (hs i).1) ht (fun i => (hs i).2)
  have hz : F 0 = 0 := isClosed_singleton.mem_of_tendsto (hk.continuousAt.mono_left nhdsWithin_le_nhds) he
  simpa only [F,h₀] using hz

end
end ZilberPink.Legendre.HeckeNull
