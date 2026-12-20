import ZilberPink.HodgeRamifiedScalar

/-!
# Descending holomorphic projective coordinates through a power substitution
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace HodgeMinors

open ComplexGerms
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] {f g : ℂ → ι → ℂ} {m : ℕ}

theorem line_of_power (hm : 0 < m) (hg : AnalyticAt ℂ g 0) (h₀ : g 0 ≠ 0)
    (he : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∃ c : ℂ, c ≠ 0 ∧ g t = c • f (t^m)) :
    ∃ b : ℂ → ι → ℂ, AnalyticAt ℂ b 0 ∧ b 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝[≠] (0:ℂ), ∃ c : ℂ, c ≠ 0 ∧ b t = c • f t := by
  obtain ⟨i,hi⟩ : ∃ i, g 0 i ≠ 0 := by
    by_contra! h
    exact h₀ (funext h)
  let a (t : ℂ) := (g t i)⁻¹ • g t
  let b (z : ℂ) := if z = 0 then a 0 else (f z i)⁻¹ • f z
  have hA := analyticAt_pi_iff.mp hg i
  have ha : AnalyticAt ℂ a 0 := (hA.inv hi).smul hg
  have h : ∀ᶠ t in 𝓝[≠] (0:ℂ), f (t^m) i ≠ 0 ∧ a t = b (t^m) := by
    filter_upwards [he,(hA.continuousAt.eventually_ne hi).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with t ht hn ht'
    obtain ⟨c,hc,he⟩ := ht
    rw [he] at hn
    refine ⟨(mul_ne_zero_iff.mp hn).2,?_⟩
    simp [a,b,pow_ne_zero _ ht',he,smul_smul,hc]

  have hb : AnalyticAt ℂ b 0 := by
    apply analyticAt_of_comp_pow hm
    apply ha.congr
    filter_upwards [eventually_nhdsWithin_iff.mp h] with t ht
    by_cases hi : t = 0
    · simp [hi,b,hm.ne']
    exact (ht hi).2
  have hh : ∀ᶠ z in 𝓝[≠] (0:ℂ), f z i ≠ 0 := eventually_of_power hm (h.mono fun _ ht => ht.1)
  refine ⟨b,hb,?_,?_⟩
  · intro hz
    have h' := congrFun hz i
    simp [a,b,hi] at h'
  filter_upwards [hh,self_mem_nhdsWithin] with t ht hn
  exact ⟨_,inv_ne_zero ht,if_neg hn⟩

end HodgeMinors
end
end ZilberPink.Coordinates
