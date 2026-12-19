import ZilberPink.GenericSliceWitnesses
import ZilberPink.AffineLine

/-!
# A witness that a slice misses a relative open set
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace GenericSlice

open ProjectiveModel
variable {A B : ModelObj}

abbrev Line := AffineLine.Space ∅

variable (f : A.X → Line) (S : Set A.X) (F : Families A)

def parameter (y : (probe F).X) : Line := f y.fst

def witnesses : Set (probe F).X :=
  {y | y.fst ∉ fiber F y.snd ∧ ∀ x ∈ S, f x = parameter f F y → x ∈ fiber F y.snd}

def exceptions : Set Line := {t | ¬ f ⁻¹' {t} ⊆ closure (S ∩ f ⁻¹' {t})}

theorem exceptions_subset : exceptions f S ⊆ ⋃ G : Families A, parameter f G '' witnesses f S G := by
  intro t ht
  obtain ⟨x,hx,hx'⟩ := not_subset.mp ht
  obtain ⟨G,y,hy⟩ := exists_family (A := A) (isClosed_closure : IsClosed (closure (S ∩ f ⁻¹' {t})))
  refine mem_iUnion.mpr ⟨G,⟨x,y⟩,⟨?_,?_⟩,hx⟩
  · change x ∉ fiber G y
    rwa [hy]
  intro z hz he
  change z ∈ fiber G y
  rw [hy]
  exact subset_closure ⟨hz,he.trans hx⟩

def Swept : Prop := ∀ x ∈ S, ∃ Y : Subvariety A.X,
  x ∈ (Y : Set A.X) ∧ (Y : Set A.X) ⊆ S ∧ ¬ (f '' (Y : Set A.X)).Subsingleton

end GenericSlice
end
end ZilberPink.Coordinates
