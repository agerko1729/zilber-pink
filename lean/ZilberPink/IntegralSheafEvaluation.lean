import ZilberPink.IntegralSheafOverlap
import ZilberPink.IntegralSheafGerms

/-!
# Evaluation of sections in the preferred stalk markings
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite

namespace LatticeSheaf

variable {B : TopCat.{0}} {r : ℕ}

namespace Frames

variable {S : B.Presheaf AddCommGrpCat.{0}} (F : Frames S r)

def T : B → B → Change r := fun y x => F.change y x y

def basis (x : B) : Fiber r ≃ₗ[ℤ] S.stalk x := (F.marking x).fiber (F.covers x)

def read {U : Opens B} (s : S.obj (op U)) (x : U) : Fiber r :=
  (F.basis x).symm (S.germ U x x.2 s)

theorem read_flat {U : Opens B} (s : S.obj (op U)) : Flat F.T (F.read s) := by
  intro x
  filter_upwards [(F.U x).isOpen.mem_nhds (F.covers x),
    (F.marking x).locally_constant (F.covers x) x.2 s] with y hy he hu
  apply (F.basis y).injective
  rw [read,LinearEquiv.apply_symm_apply]
  change S.germ U y hu s = (F.marking y).fiber (F.covers y) ((F.change y x y).mulVec (F.read s x))
  rw [F.agrees y x y (F.covers y) hy]
  exact (((F.marking x).fiber hy).apply_symm_apply _).symm.trans
    (congrArg ((F.marking x).fiber hy) (he hy hu))

def eval (U : Opens B) : S.obj (op U) →+ sections F.T U where
  toFun s := ⟨F.read s,F.read_flat s⟩
  map_zero' := Subtype.ext (funext fun x => by simp [read])
  map_add' s t := Subtype.ext (funext fun x => by simp [read])

def hom : S ⟶ presheaf F.T where
  app U := AddCommGrpCat.ofHom (F.eval U.unop)
  naturality U V i := by
    ext s
    apply Subtype.ext
    funext x
    exact congrArg (F.basis x).symm (S.germ_res_apply i.unop x x.2 s)

end Frames

end LatticeSheaf
end
end ZilberPink.Coordinates
