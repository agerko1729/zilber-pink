import ZilberPink.CharacterOverlap
import ZilberPink.CharacterCover

/-!
# Transporting a function on the based fundamental group
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Cut Hermitian

variable {B : Type*} [TopologicalSpace B] {q : ℕ} (D : Family B q)

variable {X Y Z : Plane} {A : Type*}

def transfer (k : X.G ≃* Y.G) : (X.G → A) ≃ (Y.G → A) where
  toFun s := s ∘ k.symm
  invFun s := s ∘ k
  left_inv s := funext fun g => congrArg s (k.symm_apply_apply g)
  right_inv s := funext fun g => congrArg s (k.apply_symm_apply g)

def Family.sheets (A : Type*) : Sheets B (fun x => (D.X x).G → A) where
  patch x := (D.chart x).patch
  mem x := (D.chart x).mem
  opened x := (D.chart x).opened
  tr x y h := transfer ((D.chart x).e y h).loops
  self x a := by rw [(D.chart x).self,Change.loops_refl]; rfl
  agree x y h := by
    filter_upwards [(D.chart x).agree_loops (D.chart y) h] with z he hx hy a
    rw [he hx hy]
    rfl

theorem Family.tr_apply (x y : B) (h : y ∈ (D.chart x).patch) (a : (D.X x).G → A) :
    (D.sheets A).tr x y h a = a ∘ ((D.chart x).e y h).loops.symm := rfl

end
end ZilberPink.Energy.Characters
