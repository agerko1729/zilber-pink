import ZilberPink.ABABlock
import ZilberPink.MTPullbackRanks
import ZilberPink.ClosedFamilyPlane
import ZilberPink.SPDimension
import ZilberPink.UFImageDimension

/-!
# Regular maps to a list of punctured affine lines

A projection retained on a smaller input has the same Zariski
image closure as on the original input. Coordinates already
constant on the original input impose no additional restriction.
-/

namespace ZilberPink.Coordinates.LineProduct

open AffineLine Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ}

structure Axis (B : ModelObj) (w : ℤ) where
  P : Finset ℂ
  system : WeightedVariation (model P) w
  f : B.X → Space P
  regular : B.M.RegularInCharts (model P) f

namespace Axis

variable (a b : Axis B w)

def pull : WeightedVariation B.M w := WeightedVariation.pullback a.regular a.system

def pair (x : B.X) : (model a.P).Product (model b.P) := ⟨a.f x, b.f x⟩

theorem pair_regular : B.M.RegularInCharts ((model a.P).segre (model b.P)) (a.pair b) :=
  a.regular.segreMk b.regular

def external :=
  a.system.V.productSum b.system.V (b.system.weight.trans a.system.weight.symm)

theorem pair_rank (Z : Subvariety B.X) :
    (b.pull.plus a.pull).V.data.a Z = (a.external b).data.a ((a.pair_regular b).imageClosure Z) :=
  ((a.external b).pullback_ranks (a.pair_regular b)
    ((model a.P).smooth_segre (model b.P) (smooth a.P) (smooth b.P)) Z).2

def curves : Set (Subvariety ((model a.P).Product (model b.P))) :=
  {Y | ((model a.P).regular_fst (model b.P)).imageClosure Y = whole (Space a.P) ∧
    ((model a.P).regular_snd (model b.P)).imageClosure Y = whole (Space b.P) ∧
    (a.external b).data.a Y < (a.external b).data.a (whole _)}

theorem image_le_product (Y : Subvariety B.X) :
    (a.pair_regular b).imageClosure Y ≤
      (model a.P).productVariety (model b.P) (a.regular.imageClosure Y) (b.regular.imageClosure Y) := by
  apply closure_minimal _ ((model a.P).productVariety (model b.P) (a.regular.imageClosure Y) (b.regular.imageClosure Y)).isClosed
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨subset_closure ⟨x, hx, rfl⟩, subset_closure ⟨x, hx, rfl⟩⟩

theorem fst_image (Y : Subvariety B.X) :
    ((model a.P).regular_fst (model b.P)).imageClosure ((a.pair_regular b).imageClosure Y) =
      a.regular.imageClosure Y := by
  apply le_antisymm
  · apply closure_minimal _ (a.regular.imageClosure Y).isClosed
    rintro _ ⟨x, hx, rfl⟩
    exact (a.image_le_product b Y hx).1
  apply closure_mono
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨a.pair b x, subset_closure ⟨x, hx, rfl⟩, rfl⟩

theorem snd_image (Y : Subvariety B.X) :
    ((model a.P).regular_snd (model b.P)).imageClosure ((a.pair_regular b).imageClosure Y) =
      b.regular.imageClosure Y := by
  apply le_antisymm
  · apply closure_minimal _ (b.regular.imageClosure Y).isClosed
    rintro _ ⟨x, hx, rfl⟩
    exact (a.image_le_product b Y hx).2
  apply closure_mono
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨a.pair b x, subset_closure ⟨x, hx, rfl⟩, rfl⟩

end Axis

variable (L : List (Axis B w))

def systems := L.map Axis.pull

def Retains (Z Y : Subvariety B.X) : Prop :=
  ∀ a ∈ L, a.regular.imageClosure Z = a.regular.imageClosure Y

theorem Retains.enlarge {Z T Y : Subvariety B.X} (h : Retains L Z Y) (hl : Z ≤ T) (hr : T ≤ Y) :
    Retains L T Y := by
  intro a ha
  refine le_antisymm (closure_mono (image_mono hr)) ?_
  rw [← h a ha]
  exact closure_mono (image_mono hl)

end
end ZilberPink.Coordinates.LineProduct
