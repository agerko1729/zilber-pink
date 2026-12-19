import ZilberPink.ACHOmission
import ZilberPink.ACHDichotomy

/-!
# Extending a holomorphic projective map over a puncture

Coordinates need only be given up to a pointwise nonzero scalar.
The extension is an ordinary holomorphic tuple nonvanishing at zero.
-/

namespace ZilberPink.Coordinates.WeightedDisk

open Set Filter
open scoped Topology

variable {I : Type*} [Fintype I] {v : ℂ → I → ℂ}

private theorem meromorphic_tuple (h : ∀ i, MeromorphicAt (fun t => v t i) 0) : MeromorphicAt v 0 := by
  classical
  choose n hn using h
  let N := ∑ i, n i
  refine ⟨N,analyticAt_pi_iff.mpr fun i => ?_⟩
  have hN : n i ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hp : AnalyticAt ℂ (fun t : ℂ => (t - 0) ^ (N - n i)) 0 :=
    (analyticAt_id.sub analyticAt_const).pow _
  simpa only [Pi.smul_apply,smul_eq_mul,← mul_assoc,← pow_add,Nat.sub_add_cancel hN] using
    hp.fun_mul (hn i)

theorem projective_extension
    (hn : ∀ᶠ t in 𝓝[≠] (0:ℂ), v t ≠ 0)
    (ha : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ i j, v t j ≠ 0 → AnalyticAt ℂ (fun s => v s i / v s j) t)
    (hd : ∀ (i j : I) (c : ℂ), (∀ᶠ t in 𝓝[≠] (0:ℂ), v t i = c * v t j) ∨
      (∀ᶠ t in 𝓝[≠] (0:ℂ), v t i ≠ c * v t j)) :
    ∃ g : ℂ → I → ℂ, AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝[≠] (0:ℂ), ∃ c : ℂ, c ≠ 0 ∧ g t = c • v t := by
  obtain ⟨j,hj⟩ : ∃ j, ∀ᶠ t in 𝓝[≠] (0:ℂ), v t j ≠ 0 := by
    by_contra! hh
    have he (j) : ∀ᶠ t in 𝓝[≠] (0:ℂ), v t j = 0 := by
      rcases hd j j 0 with he | he
      · simpa only [zero_mul] using he
      obtain ⟨t,ht,he⟩ := ((hh j).and_eventually he).exists
      exact (he (by simp [ht])).elim
    obtain ⟨t,ht,he⟩ := (hn.and (eventually_all.mpr he)).exists
    exact ht (funext he)
  let f := fun t i => v t i / v t j
  have hF : MeromorphicAt f 0 := by
    refine meromorphic_tuple fun i => meromorphic_of_dichotomy ((ha.and hj).mono fun t h => h.1 i j h.2) fun c => ?_
    rcases hd i j c with he | he
    · left
      filter_upwards [he,hj] with t ht hj'
      exact (div_eq_iff hj').mpr ht
    right
    filter_upwards [he,hj] with t ht hj' hc
    exact ht ((div_eq_iff hj').mp hc)
  obtain ⟨n,hF⟩ := hF
  let F := fun t : ℂ => (t - 0)^n • f t
  change AnalyticAt ℂ F 0 at hF
  have he : ∀ᶠ t in 𝓝[≠] (0:ℂ), F t ≠ 0 := by
    filter_upwards [hj,self_mem_nhdsWithin] with t ht ht' he
    have he' := congrFun he j
    simp [F,f,ht,show t ≠ 0 from ht'] at he'
  have ho : analyticOrderAt F 0 ≠ ⊤ := by
    intro h
    obtain ⟨t,ht,he⟩ := (he.and ((analyticOrderAt_eq_top.mp h).filter_mono nhdsWithin_le_nhds)).exists
    exact ht he
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp ho
  obtain ⟨g,hg,hg₀,hge⟩ := hF.analyticOrderAt_eq_natCast.mp hm.symm
  refine ⟨g,hg,hg₀,?_⟩
  filter_upwards [hj,self_mem_nhdsWithin,hge.filter_mono nhdsWithin_le_nhds] with t ht hn' he'
  have hne : t ≠ 0 := hn'
  refine ⟨(t^m)⁻¹ * t^n / v t j,div_ne_zero
    (mul_ne_zero (inv_ne_zero (pow_ne_zero _ hne)) (pow_ne_zero _ hne)) ht,funext fun i => ?_⟩
  have h := congrFun he' i
  simp only [F,f,Pi.smul_apply,smul_eq_mul,sub_zero] at h ⊢
  calc
    g t i = (t^m)⁻¹ * (t^m * g t i) := (inv_mul_cancel_left₀ (pow_ne_zero _ hne) _).symm
    _ = _ := by rw [← h]; ring

theorem projective_extension_of_tests
    (hn : ∀ᶠ t in 𝓝[≠] (0:ℂ), v t ≠ 0)
    (ha : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ i j, v t j ≠ 0 → AnalyticAt ℂ (fun s => v s i / v s j) t)
    (hw : ∀ (i j : I) (c : ℂ), ∃ q : ℂ → ℝ,
      (∀ᶠ t in 𝓝[≠] (0:ℂ), Test q t ∧ (q t = 0 ↔ v t i = c * v t j)) ∧
      Tendsto (fun t => q t * ‖t‖) (𝓝[≠] 0) (𝓝 0)) :
    ∃ g : ℂ → I → ℂ, AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝[≠] (0:ℂ), ∃ c : ℂ, c ≠ 0 ∧ g t = c • v t := by
  refine projective_extension hn ha fun i j c => ?_
  obtain ⟨q,hq,hb⟩ := hw i j c
  rcases zero_dichotomy (hq.mono fun _ h => h.1) hb with he | he
  · exact Or.inl ((hq.and he).mono fun _ h => h.1.2.mp h.2)
  exact Or.inr ((hq.and he).mono fun _ h => mt h.1.2.mpr h.2)

end ZilberPink.Coordinates.WeightedDisk
