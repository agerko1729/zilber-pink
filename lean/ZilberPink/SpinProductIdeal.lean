import ZilberPink.SpinDimensionPullback
import ZilberPink.SpinDimensionIndex

/-! Lifting simple ideals under a rational embedding of a Lie direct summand. -/

namespace ZilberPink.Fuchsian.SpinSquare.Product

open Dimension Matrix Module Coordinates Set Function
noncomputable section

variable {A B : ModelObj} {r s : ℕ} {V : Variation A.M r} {W : Variation B.M s} {x : A.X} {y : B.X}
    {D : V.MonodromySplit A.smooth x} {E : W.MonodromySplit B.smooth y}

structure Axis (D : V.MonodromySplit A.smooth x) (E : W.MonodromySplit B.smooth y) where
  l : Mat r →ₗ[ℂ] Mat s
  inj : Injective l
  br : ∀ X Y, l (X*Y-Y*X) = l X * l Y - l Y * l X
  rational : ∀ (σ : ℂ ≃+* ℂ) X, l (X.map σ) = (l X).map σ
  mem : ∀ X ∈ D.movingLie ℂ, l X ∈ E.movingLie ℂ
  action : ∀ Y ∈ E.movingLie ℂ, ∃ X ∈ D.movingLie ℂ, ∀ T, Y * l T - l T * Y = l (X*T-T*X)

namespace Axis
variable (F : Axis D E)

def hom : D.movingLie ℂ →ₗ⁅ℂ⁆ E.movingLie ℂ where
  toFun X := ⟨F.l X.val,F.mem X.val X.property⟩
  map_add' X Y := Subtype.ext (F.l.map_add X.val Y.val)
  map_smul' c X := Subtype.ext (F.l.map_smul c X.val)
  map_lie' := fun {X Y} => Subtype.ext (F.br X.val Y.val)

theorem injective : Injective F.hom := fun _ _ h => Subtype.ext (F.inj (congrArg Subtype.val h))

def push (I : LieIdeal ℂ (D.movingLie ℂ)) : LieIdeal ℂ (E.movingLie ℂ) where
  toSubmodule := I.toSubmodule.map F.hom.toLinearMap
  lie_mem := by
    rintro Y _ ⟨T,hT,rfl⟩
    obtain ⟨X,hX,h⟩ := F.action Y.val Y.property
    exact ⟨⁅(⟨X,hX⟩ : D.movingLie ℂ),T⁆,I.lie_mem hT,Subtype.ext (h T.val).symm⟩

private theorem push_ne_bot {I : LieIdeal ℂ (D.movingLie ℂ)} (hI : I ≠ ⊥) : F.push I ≠ ⊥ := by
  intro h
  apply hI
  refine bot_unique fun X hx => ?_
  have hh : F.hom X ∈ F.push I := ⟨X,hx,rfl⟩
  rw [h,LieSubmodule.mem_bot] at hh
  exact F.injective (hh.trans (map_zero F.hom).symm)

theorem exists_atom {J : LieIdeal ℂ (E.movingLie ℂ)} (hJ : IsAtom J) (hle : J ≤ F.push ⊤) :
    ∃ I : LieIdeal ℂ (D.movingLie ℂ), IsAtom I ∧ F.push I = J := by
  have hn : J.comap F.hom ≠ ⊥ := by
    intro h
    apply hJ.ne_bot
    refine bot_unique fun Y hy => ?_
    obtain ⟨X,_,rfl⟩ := hle hy
    have hh : X ∈ J.comap F.hom := hy
    rw [h,LieSubmodule.mem_bot] at hh
    rw [hh,map_zero]
    exact LieSubmodule.zero_mem _
  obtain ⟨I,hI,hi⟩ := (eq_bot_or_exists_atom_le (J.comap F.hom)).resolve_left hn
  have hj : F.push I ≤ J := by
    rintro _ ⟨X,hX,rfl⟩
    exact hi hX
  exact ⟨I,hI,(hJ.le_iff_eq (F.push_ne_bot hI.ne_bot)).mp hj⟩

end Axis

end
end ZilberPink.Fuchsian.SpinSquare.Product
