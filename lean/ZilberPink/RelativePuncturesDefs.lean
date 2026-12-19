import ZilberPink.MTBlock
import ZilberPink.AABSquare

/-!
# Exactness of loops along a projection

A loop whose projection contracts can be represented by
a loop in its own fiber, with its base point fixed.
-/

namespace ZilberPink.PathCover

open Coordinates Path.Homotopic.Quotient

def LoopExactAt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) (x : X) : Prop :=
  ∀ γ : Path x x, mk (γ.map f.continuous) = refl (f x) →
    ∃ δ : Path x x, (∀ t, f (δ t) = f x) ∧ mk δ = mk γ

def LoopExact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) : Prop :=
  ∀ x, LoopExactAt f x

variable {d e : ℕ} (p : MvPolynomial (Fin (d+e)) ℂ) (U : Set (Vec d))

def relativeOpen : Set (Vec (d+e)) := {z | HodgeSum.left z ∈ U ∧ MvPolynomial.eval z p ≠ 0}

def relativeProj : C(relativeOpen p U,U) where
  toFun x := ⟨HodgeSum.left x.val,x.property.1⟩
  continuous_toFun := by
    have h : Continuous (fun x : relativeOpen p U => HodgeSum.left x.val) :=
      continuous_pi fun i => (continuous_apply (Fin.castAdd e i)).comp continuous_subtype_val
    exact h.subtype_mk _

end ZilberPink.PathCover
