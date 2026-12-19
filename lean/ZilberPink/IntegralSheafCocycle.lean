import ZilberPink.IntegralSheafOverlap
import ZilberPink.IntegralSheafGerms

/-!
# Realizing a locally constant integral cocycle as sheaf frames
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite

namespace LatticeSheaf

variable {B : TopCat.{0}} {r : ℕ}

structure Cocycle (B : TopCat.{0}) (r : ℕ) where
  U : B → Opens B
  covers : ∀ x, x ∈ U x
  c : B → B → B → Change r
  self : ∀ i x, x ∈ U i → c i i x = 1
  comp : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → c i j x * c j k x = c i k x
  near : ∀ i j x, x ∈ U i → x ∈ U j → ∀ᶠ y in 𝓝 x, c i j y = c i j x

namespace Cocycle

variable (D : Cocycle B r)

def T : B → B → Change r := fun y x => D.c y x y

theorem flat (i : B) (v : Fiber r) : Flat D.T (fun y : D.U i => (D.c y i y).mulVec v) := by
  intro x
  filter_upwards [(D.U x).isOpen.mem_nhds (D.covers x),D.near _ _ _ (D.covers x) x.2] with y hy he hu
  change (D.c y i y).mulVec v = (D.c y x y).mulVec ((D.c x i x).mulVec v)
  rw [← he,Matrix.mulVec_mulVec,D.comp _ _ _ _ (D.covers y) hy hu]

def columns (i : B) : Fiber r →+ sections D.T (D.U i) where
  toFun v := ⟨fun x : D.U i => (D.c x i x).mulVec v,D.flat i v⟩
  map_zero' := Subtype.ext (funext fun x => Matrix.mulVec_zero (D.c x i x))
  map_add' a b := Subtype.ext (funext fun x => Matrix.mulVec_add (D.c x i x) a b)

theorem inverse {i j x : B} (hi : x ∈ D.U i) (hj : x ∈ D.U j) :
    LeftInverse (D.c i j x).mulVec (D.c j i x).mulVec := by
  intro v
  rw [Matrix.mulVec_mulVec,D.comp i j i x hi hj hi,D.self _ _ hi,Matrix.one_mulVec]

def marking (i : B) : Marking (presheaf D.T) r (D.U i) :=
  markingOfValues D.T (D.columns i) (fun y => ⟨(D.inverse y.2 (D.covers y)).injective,
    (D.inverse (D.covers y) y.2).surjective⟩)

def frames : Frames (presheaf D.T) r where
  U := D.U
  covers := D.covers
  marking := D.marking
  change := D.c
  agrees i j x hi hj v := by
    apply (germ_iff_value D.T hi hj (D.columns i ((D.c i j x).mulVec v)) (D.columns j v)).mpr
    change (D.c x i x).mulVec ((D.c i j x).mulVec v) = (D.c x j x).mulVec v
    rw [Matrix.mulVec_mulVec,D.comp x i j x (D.covers x) hi hj]

end Cocycle

end LatticeSheaf
end
end ZilberPink.Coordinates
