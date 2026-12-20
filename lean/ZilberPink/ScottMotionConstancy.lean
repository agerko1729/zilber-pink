import ZilberPink.ArithmeticOrbitChart

/-! Analytic readings with countable range on nearby arithmetic conjugates are locally constant. -/

namespace ZilberPink.ScottMotion

open Set Filter Function Coordinates LowerDimension Metric
open scoped Topology
noncomputable section

variable {h k : ℕ} {p : Vec h} (C : Specialization.Chart p k)

theorem constant_of_countable {K : Set ℂ} (hK : K.Countable) {f : Vec k → ℂ} (ha : AnalyticAt ℂ f 0)
    (hf : ∀ᶠ t in 𝓝 0, (∃ σ : ArithmeticAut, σ ∘ p = C.g t) → f t ∈ K) :
    ∀ᶠ t in 𝓝 0, f t = f 0 := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (C.analytic.eventually_analyticAt.and (C.lands.and (ha.eventually_analyticAt.and hf)))
  let U := ball (0 : Vec k) r
  have h₀ : 0 ∈ U := mem_ball_self hr
  have hc : IsPreconnected U := (isConnected_ball hr).isPreconnected
  have he := small_off_orbit C isOpen_ball hc h₀ (fun _ ht => (h ht).1) (fun _ ht => (h ht).2.1)
  by_contra hn
  have hz (z : ℂ) : Small k {t ∈ U | f t = z} := by
    have hu : ∃ t ∈ U, f t ≠ z := by
      by_contra! hu
      exact hn (Filter.mem_of_superset (ball_mem_nhds _ hr) (fun t ht => (hu t ht).trans (hu _ h₀).symm))
    obtain ⟨t,ht,hu⟩ := hu
    have hh := small_zeros (f:=fun t => f t-z) isOpen_ball hc
      (fun _ ht => (h ht).2.2.1.fun_sub analyticAt_const) ⟨t,ht,sub_ne_zero.mpr hu⟩
    simpa only [sub_eq_zero] using hh
  letI : Countable K := hK.to_subtype
  let E := fun z : Option K => z.elim {t ∈ U | ¬ ∃ σ : ArithmeticAut, σ ∘ p = C.g t}
    (fun w => {t ∈ U | f t = w.val})
  have he' (z : Option K) : Small k (E z) := by
    cases z with
    | none => exact he
    | some w => exact hz w.val
  have hs : Small k U := by
    apply (Small.union he').subset
    intro t ht
    by_cases hg : ∃ σ : ArithmeticAut, σ ∘ p = C.g t
    · let z : K := ⟨f t,(h ht).2.2.2 hg⟩
      exact mem_iUnion_of_mem (some z) ⟨ht,rfl⟩
    exact mem_iUnion_of_mem none ⟨ht,hg⟩
  obtain ⟨t,ht,hn⟩ := mem_closure_iff_nhds.mp (hs.dense_complement 0) _ (ball_mem_nhds _ hr)
  exact hn ht

theorem closed_on_chart {E : Type} [TopologicalSpace E] {U : Set E} (hu : IsClosed U)
    {f : Vec k → E} (ha : ∀ᶠ t in 𝓝 0, ContinuousAt f t)
    (hf : ∀ᶠ t in 𝓝 0, (∃ σ : ArithmeticAut, σ ∘ p = C.g t) → f t ∈ U) :
    ∀ᶠ t in 𝓝 0, f t ∈ U := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (C.analytic.eventually_analyticAt.and (C.lands.and (ha.and hf)))
  let B := ball (0 : Vec k) r
  have he := small_off_orbit C isOpen_ball (isConnected_ball hr).isPreconnected (mem_ball_self hr)
    (fun _ ht => (h ht).1) (fun _ ht => (h ht).2.1)
  filter_upwards [ball_mem_nhds _ hr] with t ht
  by_contra hn
  have hW : ∀ᶠ u in 𝓝 t, u ∈ B ∧ f u ∉ U :=
    inter_mem (isOpen_ball.mem_nhds ht) ((h ht).2.2.1.eventually (hu.isOpen_compl.mem_nhds hn))
  obtain ⟨u,⟨hu,hn⟩,he⟩ := mem_closure_iff_nhds.mp (he.dense_complement t) _ hW
  exact he ⟨hu,fun hs => hn ((h hu).2.2.2 hs)⟩

end
end ZilberPink.ScottMotion
