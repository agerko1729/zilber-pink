import ZilberPink.OrbitBoundProjection
import ZilberPink.ProductOrbitDrop

/-!
# The strict defect test on points
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {m r : ℕ} {M : ProjectiveModel X m}

/-- On one nonempty Zariski open, the point orbit dimension drops
by at most the dimension of the source. -/
def OpenPointBound (V : Variation M r) : Prop :=
  ∃ O : Set X, IsOpen O ∧ O.Nonempty ∧ ∀ x ∈ O, V.data.a (whole X) - V.pointOrbitRank x ≤ sdim (whole X)

variable {A B : ModelObj} {U : Variation A.M r}

theorem OpenOrbitBound.points (h : U.OpenOrbitBound) : U.OpenPointBound := by
  letI := A.M.t1
  obtain ⟨O,ho,hn,hh⟩ := h
  refine ⟨O,ho,hn,fun x hx => ?_⟩
  have hb := hh (point x) ⟨x,rfl,hx⟩
  have hd : 0 ≤ sdim (point x) := Int.natCast_nonneg _
  rw [U.domain_point] at hb
  omega

theorem OpenPointBound.pullback_finite (h : U.OpenPointBound) {f : B.X → A.X}
    (hf : B.M.RegularInCharts A.M f) (ho : Surjective f) (hh : ∀ x, (f ⁻¹' {x}).Finite) :
    (U.pullback hf).OpenPointBound := by
  obtain ⟨O,hu,⟨x,hx⟩,hb⟩ := h
  obtain ⟨y,rfl⟩ := ho x
  refine ⟨f ⁻¹' O,hu.preimage hf.continuous,⟨y,hx⟩,fun z hz => ?_⟩
  have he := hf.imageClosure_whole ho.denseRange
  rw [U.pullback_pointOrbitRank,(U.pullback_ranks hf A.smooth _).2,
    ← hf.sdim_imageClosure_of_finite_fibers hh,he]
  exact hb _ hz

variable {s : ℕ} {V : Variation A.M s}

theorem OpenPointBound.representation (h : U.OpenPointBound) (he : U.LocalHodgeRepresentation V) :
    V.OpenPointBound := by
  letI := A.M.t1
  obtain ⟨O,ho,hn,hh⟩ := h
  refine ⟨O,ho,hn,fun x hx => ?_⟩
  have hb := hh x hx
  have hi := he.increment A.smooth (le_whole (point x))
  rw [U.domain_point,V.domain_point] at hi
  omega

theorem OpenPointBound.orbit (h : U.OpenPointBound) (he : ∀ Y, U.data.a Y = V.data.a Y) :
    V.OpenPointBound := by
  letI := A.M.t1
  obtain ⟨O,ho,hn,hh⟩ := h
  refine ⟨O,ho,hn,fun x hx => ?_⟩
  rw [← he,← V.domain_point,← he,U.domain_point]
  exact hh x hx

end Variation
end
end ZilberPink.Coordinates
