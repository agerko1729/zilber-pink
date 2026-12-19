import ZilberPink.MixedImageAvoid

/-!
# Compact coverage of a local union of analytic images
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ImagePatch
variable (B : Set (ImagePatch n))

def regions := ⋃ P ∈ B, P.region
def cores := ⋃ P ∈ B, P.core
def top (k : ℕ) := {P ∈ B | P.rank = k}
def lower (k : ℕ) := {P ∈ B | P.rank < k}

theorem cores_sub : cores B ⊆ regions B :=
  iUnion₂_mono (fun P _ => P.core_subset)

theorem compact_cores (h : B.Finite) : IsCompact (cores B) :=
  h.isCompact_biUnion fun P _ => P.compact_core

/-- The compact cores cover the set locally and the open source domains map into its closure. -/
structure Presents (S : Set (Vec n)) (x : Vec n) (k : ℕ) : Prop where
  finite : B.Finite
  bound : ∀ P ∈ B, P.rank ≤ k
  maps : regions B ⊆ closure S
  covers : ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ cores B

namespace Presents
variable {B} (h : Presents B S x k)
include h

theorem covers_closure : ∀ᶠ y in 𝓝 x, y ∈ closure S → y ∈ cores B := by
  filter_upwards [h.covers.eventually_nhds] with y hy hs
  exact (compact_cores B h.finite).isClosed.mem_of_frequently_of_tendsto
    (((mem_closure_iff_frequently.mp hs).and_eventually hy).mono fun _ he => he.2 he.1) tendsto_id

theorem high_maps : regions (top B k) ⊆ closure S := by
  intro y hy
  obtain ⟨P,hp,ht⟩ := mem_iUnion₂.mp hy
  exact h.maps (mem_iUnion₂.mpr ⟨P,hp.1,ht⟩)

theorem split {y : Vec n} (hy : y ∈ cores B) :
    y ∈ cores (top B k) ∨ y ∈ cores (lower B k) := by
  obtain ⟨P,hp,ht⟩ := mem_iUnion₂.mp hy
  rcases (h.bound P hp).eq_or_lt with he|hl
  · exact Or.inl (mem_iUnion₂.mpr ⟨P,⟨hp,he⟩,ht⟩)
  · exact Or.inr (mem_iUnion₂.mpr ⟨P,⟨hp,hl⟩,ht⟩)

end Presents
end ImagePatch
end
end ZilberPink.Coordinates
