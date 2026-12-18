import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Separation.Basic
import ZilberPink.Comparison

/-!
# Ordinary points and the rank comparison (§§8.1–8.2)
-/

namespace ZilberPink

open Module

/-- The last specialization step in the argument adapted from Long and
Le Blanc. Write an equation in a linearly independent coefficient basis
over the ground field. Each component function takes ground-field
values on the approximating points. A neighborhood or sequence can
be replaced by an arbitrary set whose closure contains the limit. -/
theorem components_vanish_at_limit
    {K E : Type*} [Field K] [Field E] [Algebra K E] [TopologicalSpace E] [T1Space E]
    {X : Type*} [TopologicalSpace X] {I : Type*} [Fintype I]
    (b : I → E) (hb : LinearIndependent K b) (f : I → X → E)
    (S : Set X) (x : X) (hx : x ∈ closure S) (hcont : ∀ i, Continuous (f i))
    (values : ∀ y ∈ S, ∀ i, ∃ a : K, algebraMap K E a = f i y)
    (zeros : ∀ y ∈ S, ∑ i, f i y * b i = 0) :
    ∀ i, f i x = 0 := by
  classical
  have hS : ∀ y ∈ S, ∀ i, f i y = 0 := by
    intro y hy
    choose c hc using values y hy
    have he : ∑ i, c i • b i = 0 := by
      simpa only [Algebra.smul_def, hc] using zeros y hy
    have hz := Fintype.linearIndependent_iff.mp hb c he
    intro i
    rw [← hc, hz i, map_zero]
  intro i
  have hc : IsClosed ((f i) ⁻¹' ({0} : Set E)) := isClosed_singleton.preimage (hcont i)
  exact closure_minimal (fun y hy => hS y hy i) hc hx

/-- Apply rank-nullity on the image of the projected graph tangent.
The kernel contains the independent corrected input tangents. In the
application the upper bound comes from the dimension of the orbit
incidence space. Neither geometric input follows from rank-nullity. -/
theorem rankEstimate_of_tangents {α : Type*} (a d : α → ℤ) (Z L : α)
    {K E F : Type*} [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup F] [Module K F]
    (M : E →ₗ[K] F) (s : ℕ) (indep : Fin s → LinearMap.ker M)
    (hi : LinearIndependent K indep)
    (hz : d Z ≤ s) (hr : a L ≤ finrank K (LinearMap.range M))
    (hupper : (finrank K E : ℤ) ≤ d L + a Z) :
    RankEstimate a d Z L := by
  have hn := hi.fintype_card_le_finrank
  rw [Fintype.card_fin] at hn
  have heq := M.finrank_range_add_finrank_ker
  unfold RankEstimate
  omega

end ZilberPink
