import ZilberPink.LegendreDeltaProduct
import ZilberPink.CMJetApprox

/-!
# Integral jets of the discriminant product
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Delta

open CM

private theorem unit_expansion : Expansion (𝓝[≠] (0 : ℂ)) id unit := by
  have ht : Tendsto (id : ℂ → ℂ) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hn : ∀ᶠ z : ℂ in 𝓝[≠] 0, id z ≠ 0 := self_mem_nhdsWithin
  have he := Expansion.parameter ht hn
  refine Expansion.of_approx ht hn fun n => ⟨_,?_,unit_asymptotic n⟩
  exact (Expansion.prod (fun i => (Expansion.const O.one_mem).sub (he.pow (i+1))) (Finset.range n)).pow 24

variable {X : Type} {l : Filter X} {q f : X → ℂ}

theorem unit_series (ht : Tendsto f l (𝓝 0)) (hne : ∀ᶠ x in l, f x ≠ 0)
    (hq : ∀ᶠ x in l, q x ≠ 0) (he : Expansion l q f) [l.NeBot] :
    Expansion l q (fun z => unit (f z)) := by
  have hv : Tendsto f l (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨ht,hne⟩
  refine unit_expansion.comp hv (he.next ht) ?_
  filter_upwards [hq,hne] with x hx hy
  exact ⟨by simp [tail,mul_div_cancel₀ _ hx],hy⟩

theorem unit_limit (ht : Tendsto f l (𝓝 0)) : Tendsto (fun z => unit (f z)) l (𝓝 1) := by
  have hu := (analytic_unit (q := 0) (by simp)).continuousAt.tendsto.comp ht
  rw [unit_zero] at hu
  exact hu

end Delta
end
end ZilberPink.Legendre
