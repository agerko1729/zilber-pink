import ZilberPink.Spectrum.Presentations.Order
import Mathlib.Data.Real.Basic
import Mathlib.Order.Hom.Basic

/-!
# Maps on volume classes

A map that respects witnessed inclusion and contracts increases
in value along such inclusions contracts every directed gap.
In particular, scalar shifts descend to order isomorphisms.
See §B2 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation.Calculus
variable {X Y G : Type*} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]
    (C : Calculus X G)

/-! ## Contracting the directed gap -/

section
variable (D : Calculus Y G) (f : X → Y)
    (hf : ∀ {x y}, C.inc x y → D.inc (f x) (f y))
    (hv : ∀ {x y}, C.inc x y → D.v (f y) - D.v (f x) ≤ C.v y - C.v x)

include hf hv in
theorem gap_map (x y : X) : D.gap (f x) (f y) ≤ C.gap x y := by
  have hh := D.join_le (hf (C.left_join x y)) (hf (C.right_join x y))
  exact (sub_le_sub_right (D.mono hh) _).trans (hv (C.right_join x y))

include hf hv in
theorem le_map {x y : X} (h : C.le x y) : D.le (f x) (f y) := by
  have hh := (C.gap_map D f hf hv x y).trans_eq ((C.le_iff_gap x y).mp h)
  exact (D.le_iff_gap _ _).mpr (le_antisymm hh (D.gap_nonneg _ _))

variable (hle : ∀ {x y}, C.le x y → D.le (f x) (f y))

def lift : C.Space →o D.Space where
  toFun := Quotient.lift (fun x => D.point (f x))
    (fun _ _ h => Quotient.sound ⟨hle h.1, hle h.2⟩)
  monotone' a b := Quotient.inductionOn₂ a b fun _ _ => hle

@[simp] theorem lift_point (x : X) : C.lift D f hle (C.point x) = D.point (f x) := rfl

end

/-! ## Scalar shifts -/

structure Action (c : ℝ → G) where
  sh : ℝ → X → X
  zero (x : X) : sh 0 x = x
  add (a b : ℝ) (x : X) : sh a (sh b x) = sh (a+b) x
  order {a b : ℝ} : a ≤ b → ∀ x, C.inc (sh a x) (sh b x)
  mono {x y : X} : C.inc x y → ∀ a, C.inc (sh a x) (sh a y)
  unit (a : ℝ) (x : X) : C.v (sh a x) = C.v x + c a

namespace Action
variable {C} {c : ℝ → G} (S : C.Action c)

theorem le_sh (a : ℝ) {x y : X} (h : C.le x y) : C.le (S.sh a x) (S.sh a y) :=
  C.le_map C (S.sh a) (fun k => S.mono k a)
    (fun _ => by rw [S.unit, S.unit, add_sub_add_right_eq_sub]) h

private def map (a : ℝ) : C.Space →o C.Space := C.lift C (S.sh a) (S.le_sh a)

private theorem comp_id (a b : ℝ) (h : a+b = 0) : (S.map a).comp (S.map b) = .id := by
  apply OrderHom.ext
  funext p
  obtain ⟨x,rfl⟩ := C.point_surjective p
  change C.point (S.sh a (S.sh b x)) = C.point x
  rw [S.add, h, S.zero]

def iso (a : ℝ) : C.Space ≃o C.Space :=
  OrderIso.ofHomInv (S.map a) (S.map (-a))
    (S.comp_id a (-a) (add_neg_cancel _)) (S.comp_id (-a) a (neg_add_cancel _))

@[simp] theorem iso_point (a : ℝ) (x : X) : S.iso a (C.point x) = C.point (S.sh a x) := rfl

@[simp] theorem iso_zero (p : C.Space) : S.iso 0 p = p := by
  obtain ⟨x,rfl⟩ := C.point_surjective p
  rw [iso_point, S.zero]

theorem iso_add (a b : ℝ) (p : C.Space) : S.iso a (S.iso b p) = S.iso (a+b) p := by
  obtain ⟨x,rfl⟩ := C.point_surjective p
  rw [iso_point, iso_point, iso_point, S.add]

theorem iso_order (p : C.Space) : Monotone (fun a => S.iso a p) := by
  obtain ⟨x,rfl⟩ := C.point_surjective p
  exact fun _ _ h => C.le_of_inc (S.order h x)

theorem iso_unit (a : ℝ) (p : C.Space) : C.value (S.iso a p) = C.value p + c a := by
  obtain ⟨x,rfl⟩ := C.point_surjective p
  exact S.unit a x

end Action
end ZilberPink.Spectrum.Presentation.Calculus
