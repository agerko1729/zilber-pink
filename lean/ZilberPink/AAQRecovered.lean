import ZilberPink.AAQPrime
import ZilberPink.AAQBoundary

/-!
# Recovering points of the model at separated affine tuples
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

variable [IrreducibleSpace X] {x : ℕ → X} (h : M.AvoidsTests L u j Z x)
    (N : Locus.MaximalSystem L u (M.chart j ∘ x))

include h in
theorem AvoidsTests.recover (hu : Tendsto u (L : Filter ℕ) atTop)
    (hM : M.StableOverAlgebraics) {E : ℕ → Finset (JetRing n)} (hE : LowHeightList L u E)
    (hm : ∀ᶠ a in (L : Filter ℕ), Z a ∈ maximalMembers (inside (M.chartCut j (E a))))
    {y : ℕ → Vec n} (hy : ∀ᶠ a in (L : Filter ℕ), y a ∈ PrimeChart.locus (N.prime a))
    (ht : ∀ p : JetRing n, (∀ e, IsAlgebraic ℚ (p.coeff e)) →
      ∀ᶠ a in (L : Filter ℕ), eval (M.chart j (x a)) p ≠ 0 → eval (y a) p ≠ 0) :
    ∀ᶠ a in (L : Filter ℕ), y a ∈ M.affinePiece j (Z a) := by
  obtain ⟨i,_,hi⟩ := h.mem.exists
  have hj : ∃ x ∈ (whole X : Set X), M.rep x j ≠ 0 := ⟨x i,mem_univ _,hi⟩
  obtain ⟨S,hS,hs⟩ := hM.chart_boundary hj
  filter_upwards [h.mem,h.prime_eq N hu hM hE hm,hy,
    (eventually_all_finset S).mpr fun p hp => ht p (hS p hp)] with a hx he ha hq
  have hv (p) (hp : p ∈ M.chartIdeal j (Z a : Set X)) : eval (y a) p = 0 := ha p (he.symm ▸ hp)
  have hl : y a ∈ PrimeChart.locus (M.chartPrime j (whole X) hj) := by
    intro p hp
    exact hv p ((M.mem_chartIdeal _ _ _).mpr fun z _ hz =>
      (M.mem_chartPrime j (whole X) hj _).mp hp z (mem_univ _) hz)
  have hx' : M.chart j (x a) ∈ M.affinePiece j (whole X) := ⟨_,mem_univ _,hx.2,rfl⟩
  obtain ⟨p,hp,hne⟩ := (hs _ (M.affinePiece_subset j (whole X) hj hx')).mp hx'
  obtain ⟨z,_,hz,heq⟩ := (hs _ hl).mpr ⟨p,hp,hq p hp hne⟩
  exact ⟨z,mem_of_chartIdeal hz (heq.symm ▸ hv),hz,heq⟩

end
end ZilberPink.Coordinates.ProjectiveModel
