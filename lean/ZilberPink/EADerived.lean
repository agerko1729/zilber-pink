import ZilberPink.AVAdjoint
import ZilberPink.LieIdeal

/-!
# The derived Lie algebra in an integral variation

The span of commutators in the generic Lie algebra is stable
under the generic group, all monodromy changes and field
automorphisms. The resulting subvariation is integral.
-/

namespace ZilberPink.Coordinates

open Set

variable {r : ℕ} {G : Set (Mat r)}

/-- Derived algebra, defined as the complex linear span of all brackets. -/
noncomputable def derivedSpan (G : Set (Mat r)) : Submodule ℂ (Mat r) :=
  Submodule.span ℂ {T | ∃ X ∈ lie G, ∃ Y ∈ lie G, T = X * Y - Y * X}

theorem bracket_mem_derivedSpan {X Y : Mat r} (hx : X ∈ lie G) (hy : Y ∈ lie G) :
    X * Y - Y * X ∈ derivedSpan G :=
  Submodule.subset_span ⟨X, hx, Y, hy, rfl⟩

theorem RationalGroup.derivedSpan_le (hG : RationalGroup G) : derivedSpan G ≤ lieSpace hG := by
  apply Submodule.span_le.mpr
  rintro _ ⟨X, hx, Y, hy, rfl⟩
  exact hG.commutator_mem_lie hx hy

theorem RationalGroup.map_derivedSpan (hG : RationalGroup G) (σ : ℂ ≃+* ℂ) (T : Mat r)
    (ht : T ∈ derivedSpan G) : T.map σ ∈ derivedSpan G := by
  induction ht using Submodule.span_induction with
  | mem T h =>
    obtain ⟨X, hx, Y, hy, rfl⟩ := h
    rw [Matrix.map_sub _ σ.map_sub, Matrix.map_mul, Matrix.map_mul]
    exact bracket_mem_derivedSpan (hG.map_mem_lie σ hx) (hG.map_mem_lie σ hy)
  | zero =>
    rw [Matrix.map_zero _ σ.map_zero]
    exact (derivedSpan G).zero_mem
  | add X Y _ _ hx hy =>
    rw [Matrix.map_add _ σ.map_add]
    exact (derivedSpan G).add_mem hx hy
  | smul c X _ hx =>
    have he : (c • X).map σ = σ c • X.map σ := by ext; simp
    rw [he]
    exact (derivedSpan G).smul_mem _ hx

theorem maps_derivedSpan_of_maps_lie {A B : Mat r} (he : B * A = 1)
    (ht : MapsTo (sandwich A B) (lie G) (lie G)) :
    MapsTo (sandwich A B) (derivedSpan G) (derivedSpan G) := by
  have hm (X Y : Mat r) : sandwich A B (X * Y) = sandwich A B X * sandwich A B Y := by
    change A * (X * Y) * B = A * X * B * (A * Y * B)
    simp only [mul_assoc]
    rw [← mul_assoc B A, he, one_mul]
  change derivedSpan G ≤ (derivedSpan G).comap (sandwich A B)
  apply Submodule.span_le.mpr
  rintro _ ⟨X, hx, Y, hy, rfl⟩
  change sandwich A B (X * Y - Y * X) ∈ derivedSpan G
  rw [map_sub, hm, hm]
  exact bracket_mem_derivedSpan (ht hx) (ht hy)

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (z : X)

theorem exists_derivedSubsystem :
    ∃ (s : ℕ) (E : IntegralEmbedding (r * r) s), E.space = EndHodge.subspace (derivedSpan (V.genericGroup z)) ∧
      Nonempty ((V.based hs z).endomorphisms.Subsystem E) := by
  let hG := V.rational_genericGroup hs z
  apply V.exists_matrixSubsystem hs z _
  · exact hG.map_derivedSpan
  · intro T ht
    have hu := isUnit_iff_ne_zero.mpr (hG.det_ne ht)
    apply maps_derivedSpan_of_maps_lie (T.nonsing_inv_mul hu)
    apply hG.sandwich_lie ht (hG.inv_mem ht)
    change T * 1 * T⁻¹ = 1
    rw [mul_one, T.mul_nonsing_inv hu]
  · intro e h
    exact maps_derivedSpan_of_maps_lie e.vl (e.maps_lie (V.monodromy_maps_genericGroup z e h))

end Variation
end ZilberPink.Coordinates
