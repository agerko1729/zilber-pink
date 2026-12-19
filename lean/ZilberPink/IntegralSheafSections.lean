import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Data.Matrix.Mul

/-!
# The abelian sheaf of flat integral sections
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite

namespace LatticeSheaf

variable {B : TopCat.{0}} {r : ℕ}

abbrev Fiber (r : ℕ) := Fin r → ℤ
abbrev Change (r : ℕ) := Matrix (Fin r) (Fin r) ℤ

variable (T : B → B → Change r)

/-- T y x reads a vector in the marking at x in the marking at y.
Only the germ in the y variable is used. -/
def Flat {U : Opens B} (f : U → Fiber r) : Prop :=
  ∀ x : U, ∀ᶠ y : B in 𝓝 x.val, ∀ hy : y ∈ U, f ⟨y,hy⟩ = (T y x).mulVec (f x)

def flatPredicate : TopCat.LocalPredicate (fun _ : B => Fiber r) where
  pred := Flat T
  res i f hf x := (hf (i x)).mono fun y h hy => h (i.le hy)
  locality f hf x := by
    obtain ⟨U,hu,i,hi⟩ := hf x
    filter_upwards [U.isOpen.mem_nhds hu,hi ⟨x,hu⟩] with y hy he _
    exact he hy

def sections (U : Opens B) : AddSubgroup (U → Fiber r) where
  carrier := {f | Flat T f}
  zero_mem' := fun x => Eventually.of_forall fun y hy => (Matrix.mulVec_zero (T y x)).symm
  add_mem' hf hg x := ((hf x).and (hg x)).mono fun y h hy => by
    simp only [Pi.add_apply,Matrix.mulVec_add,h.1 hy,h.2 hy]
  neg_mem' hf x := (hf x).mono fun y h hy => by
    simp only [Pi.neg_apply,Matrix.mulVec_neg,h hy]

def presheaf : B.Presheaf AddCommGrpCat where
  obj U := AddCommGrpCat.of (sections T U.unop)
  map i := AddCommGrpCat.ofHom
    { toFun := fun f => ⟨fun x => f.1 (i.unop x),(flatPredicate T).res i.unop f.1 f.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

def sheaf : B.Sheaf AddCommGrpCat :=
  ⟨presheaf T,(TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) _).mpr
    (TopCat.subpresheafToTypes.isSheaf (flatPredicate T))⟩

end LatticeSheaf
end
end ZilberPink.Coordinates
