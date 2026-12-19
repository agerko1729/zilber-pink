import ZilberPink.IntegralSheafIso
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The local system condition in terms of sections on all smaller opens
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite

namespace LatticeSheaf

variable {B : TopCat.{0}} {r : ℕ}

theorem constant_iff {U : Opens B} (f : U → Fiber r) :
    IsLocallyConstant f ↔ ∀ x : U, ∀ᶠ y : B in 𝓝 x.val, ∀ hy : y ∈ U, f ⟨y,hy⟩ = f x := by
  rw [IsLocallyConstant.iff_eventually_eq]
  apply forall_congr'
  intro x
  rw [nhds_subtype, eventually_comap]
  constructor
  · exact fun h => h.mono fun y hy hu => hy ⟨y,hu⟩ rfl
  · exact fun h => h.mono fun y hy w hw => by subst y; exact hy w.2

variable (S : B.Presheaf AddCommGrpCat.{0})

/-- On every open V inside U, restriction-compatible additive
coordinates identify the sections exactly with locally constant
functions into the fixed free lattice. -/
structure ConstantOn (r : ℕ) (U : Opens B) where
  read : ∀ (V : Opens B), V ≤ U → S.obj (op V) →+ (V → Fiber r)
  inj : ∀ V h, Injective (read V h)
  image : ∀ V h f, f ∈ Set.range (read V h) ↔ IsLocallyConstant f
  res : ∀ {V W : Opens B} (i : V ⟶ W) (h : W ≤ U) (s : S.obj (op W)) (x : V),
    read V (i.le.trans h) (S.map i.op s) x = read W h s (i x)

def LocalSystem (r : ℕ) : Prop :=
  ∀ x : B, ∃ U : Opens B, x ∈ U ∧ Nonempty (ConstantOn S r U)

namespace Frames

variable {A : B.Sheaf AddCommGrpCat.{0}} (F : Frames A.presheaf r) (i : B) (V : Opens B) (hV : V ≤ F.U i)

def readOn : A.presheaf.obj (op V) →+ (V → Fiber r) where
  toFun s x := ((F.marking i).fiber (hV x.2)).symm (A.presheaf.germ V x x.2 s)
  map_zero' := funext fun _ => by simp
  map_add' _ _ := funext fun _ => by simp

theorem readOn_injective : Injective (F.readOn i V hV) := by
  intro s t he
  apply TopCat.Presheaf.section_ext A V
  exact fun x hx => ((F.marking i).fiber (hV hx)).symm.injective (congrFun he ⟨x,hx⟩)

theorem readOn_constant (s : A.presheaf.obj (op V)) : IsLocallyConstant (F.readOn i V hV s) :=
  (constant_iff _).mpr fun x => ((F.marking i).locally_constant (hV x.2) x.2 s).mono fun _ he hy => he (hV hy) hy

end Frames

end LatticeSheaf
end
end ZilberPink.Coordinates
