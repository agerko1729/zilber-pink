import ZilberPink.SPVariety
import ZilberPink.UFFiberDimension
import ZilberPink.Curve

/-!
# Irreducible components of a Segre projection fiber

Adjoining a fixed first coordinate identifies the subvarieties of
a slice with the subvarieties of the corresponding projection fiber.
This identification preserves and reflects maximality.
-/

namespace ZilberPink

open Set

theorem maximalMembers_image {α β : Type*} [PartialOrder α] [PartialOrder β]
    (f : α ↪o β) (U : Set α) : maximalMembers (f '' U) = f '' maximalMembers U := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hm⟩
    exact ⟨x, ⟨hx, fun z hz h => hm (f z) ⟨z, hz, rfl⟩ (f.lt_iff_lt.mpr h)⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hm⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ h
    exact hm z hz (f.lt_iff_lt.mp h)

namespace Coordinates.ProjectiveModel

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    (M : ProjectiveModel X n) (N : ProjectiveModel T m)

def segreSlice (Y : Subvariety (M.Product N)) (x : X) : Set T :=
  {y | Product.mk x y ∈ (Y : Set (M.Product N))}

variable [T1Space X]

def sliceEmbedding (x : X) : Subvariety T ↪o Subvariety (M.Product N) :=
  OrderEmbedding.ofMapLEIff (M.productVariety N (ZilberPink.point x)) fun Z W => by
    constructor
    · intro h y hy
      have hm : Product.mk x y ∈ (M.productVariety N (ZilberPink.point x) Z : Set (M.Product N)) :=
        ⟨rfl, hy⟩
      exact (h hm).2
    · exact fun h _ hu => ⟨hu.1, h hu.2⟩

theorem sliceEmbedding_inside (Y : Subvariety (M.Product N)) (x : X) :
    M.sliceEmbedding N x '' inside (M.segreSlice N Y x) = inside (fiberIn Product.fst Y x) := by
  apply Subset.antisymm
  · rintro _ ⟨Z, hZ, rfl⟩ ⟨u, v⟩ ⟨he, hv⟩
    change u = x at he
    subst u
    exact ⟨hZ hv, rfl⟩
  · intro A hA
    let g : T → M.Product N := Product.mk x
    have he : Product.snd '' (A : Set (M.Product N)) = g ⁻¹' (A : Set _) := by
      ext y
      constructor
      · rintro ⟨⟨u, v⟩, hu, rfl⟩
        have hx : u = x := (hA hu).2
        subst u
        exact hu
      · exact fun h => ⟨g y, h, rfl⟩
    let Z : Subvariety T := ⟨g ⁻¹' (A : Set _),
      he ▸ A.isIrreducible.image Product.snd (M.regular_snd N).continuous.continuousOn,
      A.isClosed.preimage (M.regular_mk_left N x).continuous⟩
    refine ⟨Z, fun _ h => (hA h).1, le_antisymm ?_ ?_⟩
    · rintro ⟨u, v⟩ ⟨hu, hv⟩
      change u = x at hu
      subst u
      exact hv
    · rintro ⟨u, v⟩ hu
      have hx : u = x := (hA hu).2
      subst u
      exact ⟨rfl, hu⟩

theorem sliceEmbedding_components (Y : Subvariety (M.Product N)) (x : X) :
    M.sliceEmbedding N x '' maximalMembers (inside (M.segreSlice N Y x)) =
      maximalMembers (inside (fiberIn Product.fst Y x)) := by
  rw [← maximalMembers_image, M.sliceEmbedding_inside]

theorem bound_components_segreSlice (Y : Subvariety (M.Product N)) :
    ∃ k : ℕ, ∀ x, (maximalMembers (inside (M.segreSlice N Y x))).Finite ∧
      (maximalMembers (inside (M.segreSlice N Y x))).ncard ≤ k := by
  obtain ⟨k, hk⟩ := (M.regular_fst N).bound_components_fiberIn Y
  refine ⟨k, fun x => ?_⟩
  obtain ⟨hfin, hn⟩ := hk x
  rw [← M.sliceEmbedding_components N Y x] at hfin hn
  rw [ncard_image_of_injective _ (M.sliceEmbedding N x).injective] at hn
  exact ⟨hfin.of_finite_image (M.sliceEmbedding N x).injective.injOn, hn⟩

end Coordinates.ProjectiveModel
end ZilberPink
