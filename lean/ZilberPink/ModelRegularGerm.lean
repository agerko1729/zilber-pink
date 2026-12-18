import ZilberPink.RegularChart
import ZilberPink.SingularLocus

/-!
# Comparing singular tests in local coordinates

A pair of mutually inverse holomorphic maps on the specified
subset germs, extending holomorphically to ambient coordinates,
preserves their regularity. This compares a model with another
image only where the germ equivalences are provided.
-/

namespace ZilberPink

open ComplexGerms Coordinates Filter Set
open scoped Topology

namespace ComplexGerms

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The two maps have holomorphic extensions in the ambient
coordinates. Inverse identities are required only on the subsets. -/
def BiholomorphicAt (S : Set E) (x : E) (T : Set F) (y : F) : Prop :=
  ∃ (f : E → F) (g : F → E), AnalyticAt ℂ f x ∧ AnalyticAt ℂ g y ∧ f x = y ∧ g y = x ∧
    (∀ᶠ u in 𝓝 x, u ∈ S → f u ∈ T ∧ g (f u) = u) ∧
    ∀ᶠ v in 𝓝 y, v ∈ T → g v ∈ S ∧ f (g v) = v

namespace BiholomorphicAt

variable {S : Set E} {x : E} {T : Set F} {y : F}

theorem symm (h : BiholomorphicAt S x T y) : BiholomorphicAt T y S x := by
  obtain ⟨f, g, hf, hg, hx, hy, hS, hT⟩ := h
  exact ⟨g, f, hg, hf, hy, hx, hT, hS⟩

theorem regularAt (h : BiholomorphicAt S x T y) {k : ℕ} (hs : RegularAt S x k) :
    RegularAt T y k := by
  obtain ⟨f, g, hf, hg, hx, hy, hS, hT⟩ := h
  obtain ⟨ψ, q, hψ, hq, hc, hl, hr⟩ := hs
  refine ⟨f ∘ ψ, q ∘ g, hf.comp_of_eq hψ hc, hq.comp_of_eq hg hy, (congrArg f hc).trans hx, ?_, ?_⟩
  · have ht : Tendsto ψ (𝓝 0) (𝓝 x) := by simpa only [hc] using hψ.continuousAt.tendsto
    filter_upwards [hl, ht.eventually hS] with t ht he
    exact ⟨(he ht.1).1, (congrArg q (he ht.1).2).trans ht.2⟩
  · have ht : Tendsto g (𝓝 y) (𝓝 x) := by simpa only [hy] using hg.continuousAt.tendsto
    filter_upwards [hT, ht.eventually hr] with v hv hr h
    exact (congrArg f (hr (hv h).1)).trans (hv h).2

theorem regularAt_iff (h : BiholomorphicAt S x T y) (k : ℕ) : RegularAt S x k ↔ RegularAt T y k :=
  ⟨h.regularAt, h.symm.regularAt⟩

end BiholomorphicAt
end ComplexGerms

namespace Coordinates.ProjectiveModel

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
  (M : ProjectiveModel X n) {x : X} {j : Fin n}

theorem mem_coordinateSingular_iff_not_regularAt (hj : M.rep x j ≠ 0) :
    x ∈ M.coordinateSingular ↔ ¬ ∃ k, RegularAt (M.affinePiece j (whole X)) (M.chart j x) k := by
  rw [M.mem_coordinateSingular_iff]
  refine not_congr (exists_congr fun k => ?_)
  exact ⟨fun ⟨P⟩ => M.regularAt_of_immersedPlot P hj, M.immersedPlot_of_regularAt hj⟩

theorem mem_coordinateSingular_iff_of_biholomorphicAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {T : Set E} {y : E} (hj : M.rep x j ≠ 0)
    (h : BiholomorphicAt (M.affinePiece j (whole X)) (M.chart j x) T y) :
    x ∈ M.coordinateSingular ↔ ¬ ∃ k, RegularAt T y k :=
  (M.mem_coordinateSingular_iff_not_regularAt hj).trans (not_congr (exists_congr h.regularAt_iff))

end Coordinates.ProjectiveModel
end ZilberPink
