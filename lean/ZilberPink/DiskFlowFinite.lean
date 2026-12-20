import ZilberPink.DiskFlowDerivatives

/-!
# Finitely many coefficient tests suffice uniformly over all the trajectories
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

namespace DifferentialTests

open MvPolynomial
variable {Y I : Type} {L : I → Y → ℂ → ℂ} {x : ℂ} {u v : Y → ℂ → ℂ}

variable {J : Type}

theorem finite_polynomials [Finite I] (p : J → MvPolynomial I ℂ) :
    ∃ S : Finset J, ∀ v : I → ℂ, (∀ i ∈ S, eval v (p i) = 0) → ∀ i, eval v (p i) = 0 := by
  classical
  obtain ⟨T,hT,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (range p)).mp
    (IsNoetherian.noetherian (Ideal.span (range p)))
  choose s hs using fun t : T => hT t.property
  refine ⟨Finset.univ.image s,fun v hv j => ?_⟩
  have hk : Ideal.span (range p) ≤ RingHom.ker (MvPolynomial.eval v) := by
    change Ideal.span (range p) = Ideal.span (↑T) at he
    rw [he,Ideal.span_le]
    intro q hq
    let t : T := ⟨q,hq⟩
    have hh := hv (s t) (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩)
    rwa [hs t] at hh
  exact hk (Ideal.subset_span (mem_range_self j))

theorem germ_zero {f : ℂ → ℂ} (ha : AnalyticAt ℂ f x) (h : ∀ k, iteratedDeriv k f x = 0) :
    ∀ᶠ z in 𝓝 x, f z = 0 := by
  apply analyticOrderAt_eq_top.mp
  by_contra hn
  obtain ⟨n,hn⟩ := ENat.exists_nat_gt hn
  exact hn.not_ge ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mpr fun k _ => h k)

/-- The list is independent of the solution and may be chosen even
when the initial set of constraints is infinite. -/
theorem Stable.finite_test [Finite I] (hl : Stable L x) {f : J → Y → ℂ → ℂ}
    (hf : ∀ j, Generated L x (f j)) :
    ∃ T : Finset (J × ℕ), ∀ y, (∀ k ∈ T, iteratedDeriv k.2 (f k.1 y) x = 0) →
      ∀ j, ∀ᶠ z in 𝓝 x, f j y z = 0 := by
  choose p hp using fun t : J × ℕ => ((hf t.1).iterate hl t.2).polynomial
  obtain ⟨T,hT⟩ := finite_polynomials p
  refine ⟨T,fun y hy j => germ_zero ((hf j).analytic hl.analytic y) fun k => ?_⟩
  exact (hp (j,k) y).trans (hT _ (fun l hl' => (hp l y).symm.trans (hy l hl')) (j,k))

end DifferentialTests

end FilteredLine
end
end ZilberPink.Fuchsian
