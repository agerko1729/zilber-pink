import ZilberPink.CollisionChart
import ZilberPink.GenericRemovable

/-! # Holomorphic extension in a bounded projective chart -/

namespace ZilberPink.Coordinates.WeightedDisk

open Filter Set ComplexGerms
open scoped Topology

noncomputable section

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype I]
    {v : E → I → ℂ} {D : E → ℝ} {g : E → ℂ} {b : E} {n : ℕ}

theorem transverse_nonzero (hg : ∀ t : ℂ, g (t • b) = t^n) : ∃ᶠ x in 𝓝 (0:E), g x ≠ 0 := by
  have ht : Tendsto (fun t : ℂ => t • b) (𝓝[≠] 0) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℂ => t • b) 0 := continuousAt_id.smul continuousAt_const
    simpa only [zero_smul] using h.tendsto.mono_left nhdsWithin_le_nhds
  by_contra! h
  obtain ⟨t,he,ht⟩ := ((ht.eventually h).and eventually_mem_nhdsWithin).exists
  rw [hg] at he
  exact pow_ne_zero _ ht he

theorem projective_extension_of_collisions (hg : ∀ t : ℂ, g (t • b) = t^n) (hg' : AnalyticAt ℂ g 0)
    (ha : ∀ i j, ∀ᶠ p in 𝓝 (0:(ℂ × E) × ℂ), Absorbs (relativeTest v D b i j)
      (relativeFactor g b) (n+1) p.1 p.2)
    (hs : Slow v D b n)
    (hr : ∀ᶠ x in 𝓝 (0:E), g x ≠ 0 → ∀ i j, v x j ≠ 0 → AnalyticAt ℂ (fun t => v t i / v t j) x) :
    ∃ G : E → I → ℂ, AnalyticAt ℂ G 0 ∧ G 0 ≠ 0 ∧
      ∀ᶠ x in 𝓝 (0:E), g x ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ G x = c • v x := by
  obtain ⟨i,C,hC⟩ := exists_bounded_chart v D g b hg ha hs
  let f := fun j t => v t j / v t i
  have hn := transverse_nonzero hg
  have h (j : I) : ∃ F : E → ℂ, AnalyticAt ℂ F 0 ∧ ∀ᶠ x in 𝓝 0, g x ≠ 0 → F x = f j x := by
    have hh : ∀ᶠ x in 𝓝 (0:E), g x ≠ 0 → AnalyticAt ℂ (f j) x ∧ ‖f j x‖ ≤ C := by
      filter_upwards [hC,hr] with x hx hr he
      exact ⟨hr he j i (hx he).1,(hx he).2 j⟩
    have h' : ∀ᶠ x in generic (0:E), AnalyticAt ℂ (f j) x ∧ ‖f j x‖ ≤ C := ⟨g,hg',hn,hh⟩
    obtain ⟨F,hF,hfg⟩ := removable_of_generic_bound (h'.mono fun _ h => h.1) (h'.mono fun _ h => h.2)
    refine ⟨F,hF,?_⟩
    filter_upwards [eventually_generic_near hfg,hF.eventually_analyticAt,hh] with x hx hF hf he
    exact tendsto_nhds_unique (hF.continuousAt.tendsto.mono_left generic_le_nhds)
      (((hf he).1.continuousAt.tendsto.mono_left generic_le_nhds).congr' hx)
  choose F hF hfg using h
  let G := fun x j => F j x
  refine ⟨G,analyticAt_pi_iff.mpr hF,?_,?_⟩
  · intro he
    have he' : F i 0 ≠ 1 := by rw [show F i 0 = 0 from congrFun he i];exact zero_ne_one
    obtain ⟨x,hx,hC,hfg,he⟩ := (hn.and_eventually (hC.and ((hfg i).and ((hF i).continuousAt.eventually_ne he')))).exists
    exact he ((hfg hx).trans (div_self (hC hx).1))
  filter_upwards [hC,eventually_all.mpr hfg] with x hC hF hx
  refine ⟨(v x i)⁻¹,inv_ne_zero (hC hx).1,funext fun j => ?_⟩
  simpa only [G,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul,f] using hF j hx

end
end ZilberPink.Coordinates.WeightedDisk
