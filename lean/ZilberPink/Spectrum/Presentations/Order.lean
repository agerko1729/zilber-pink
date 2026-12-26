import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.ModularLattice
import Mathlib.Tactic.Abel

/-!
# The order defined by a vanishing volume gap

The operations on representatives carry witnesses of inclusion.
The directed gap is subadditive and contracts under join and meet.
Its zero relation is therefore a preorder even when the witness
relation has no composition law.

See §B2 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*. Only order and addition in the value group are used.
-/

namespace ZilberPink.Spectrum.Presentation

structure Calculus (X G : Type*) [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G] where
  join : X → X → X
  meet : X → X → X
  v : X → G
  inc : X → X → Prop
  refl (x : X) : inc x x
  left_join (x y : X) : inc x (join x y)
  right_join (x y : X) : inc y (join x y)
  meet_left (x y : X) : inc (meet x y) x
  meet_right (x y : X) : inc (meet x y) y
  join_le {x y z : X} : inc x z → inc y z → inc (join x y) z
  le_meet {x y z : X} : inc x y → inc x z → inc x (meet y z)
  join_mono {x x' y y' : X} : inc x x' → inc y y' → inc (join x y) (join x' y')
  meet_mono {x x' y y' : X} : inc x x' → inc y y' → inc (meet x y) (meet x' y')
  mono {x y : X} : inc x y → v x ≤ v y
  val (x y : X) : v (join x y) + v (meet x y) = v x + v y

namespace Calculus
variable {X G : Type*} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]
    (C : Calculus X G)

/-! ## The directed gap -/

def gap (x y : X) := C.v (C.join x y) - C.v y

theorem gap_eq (x y : X) : C.gap x y = C.v x - C.v (C.meet x y) :=
  sub_eq_sub_iff_add_eq_add.mpr (C.val x y)

theorem gap_nonneg (x y : X) : 0 ≤ C.gap x y :=
  sub_nonneg.mpr (C.mono (C.right_join x y))

private theorem join_swap (x y : X) : C.inc (C.join x y) (C.join y x) :=
  C.join_le (C.right_join y x) (C.left_join y x)

private theorem meet_swap (x y : X) : C.inc (C.meet x y) (C.meet y x) :=
  C.le_meet (C.meet_right x y) (C.meet_left x y)

theorem gap_mono {x x' y y' : X} (hl : C.inc x x') (hr : C.inc y' y) :
    C.gap x y ≤ C.gap x' y' := by
  calc
    C.gap x y ≤ C.gap x' y := sub_le_sub_right (C.mono (C.join_mono hl (C.refl y))) _
    _ ≤ _ := by
      rw [gap_eq, gap_eq]
      exact sub_le_sub_left (C.mono (C.meet_mono (C.refl x') hr)) _

theorem gap_triangle (x y z : X) : C.gap x z ≤ C.gap x y + C.gap y z := by
  have hh := add_le_add (C.mono (C.join_mono (C.left_join x y) (C.right_join y z)))
    (C.mono (C.le_meet (C.right_join x y) (C.left_join y z)))
  rw [C.val] at hh
  calc
    C.gap x z = (C.v (C.join x z) + C.v y) - (C.v y + C.v z) := by unfold gap; abel
    _ ≤ (C.v (C.join x y) + C.v (C.join y z)) - (C.v y + C.v z) := sub_le_sub_right hh _
    _ = _ := by unfold gap; abel

theorem gap_join_right (x y z : X) : C.gap (C.join x z) (C.join y z) ≤ C.gap x y := by
  refine le_trans (b := C.gap x (C.join y z)) ?_ (C.gap_mono (C.refl x) (C.left_join y z))
  exact sub_le_sub_right (C.mono (C.join_le (C.join_mono (C.refl x) (C.right_join y z))
    (C.right_join x (C.join y z)))) _

theorem gap_meet_left (x y z : X) : C.gap (C.meet z x) (C.meet z y) ≤ C.gap x y := by
  refine le_trans (b := C.gap (C.meet z x) y) ?_ (C.gap_mono (C.meet_right z x) (C.refl y))
  rw [gap_eq, gap_eq]
  exact sub_le_sub_left (C.mono (C.le_meet (C.meet_left (C.meet z x) y)
    (C.meet_mono (C.meet_left z x) (C.refl y)))) _

theorem gap_join_left (x y z : X) : C.gap (C.join z x) (C.join z y) ≤ C.gap x y :=
  (C.gap_mono (C.join_swap z x) (C.join_swap y z)).trans (C.gap_join_right x y z)

theorem gap_meet_right (x y z : X) : C.gap (C.meet x z) (C.meet y z) ≤ C.gap x y :=
  (C.gap_mono (C.meet_swap x z) (C.meet_swap z y)).trans (C.gap_meet_left x y z)

theorem gap_join (x x' y y' : X) : C.gap (C.join x y) (C.join x' y') ≤ C.gap x x' + C.gap y y' :=
  (C.gap_triangle _ (C.join x' y) _).trans (add_le_add (C.gap_join_right x x' y) (C.gap_join_left y y' x'))

theorem gap_meet (x x' y y' : X) : C.gap (C.meet x y) (C.meet x' y') ≤ C.gap x x' + C.gap y y' :=
  (C.gap_triangle _ (C.meet x' y) _).trans (add_le_add (C.gap_meet_right x x' y) (C.gap_meet_left y y' x'))

/-! ## The induced preorder -/

def le (x y : X) : Prop := C.v (C.join x y) = C.v y

theorem le_iff_gap (x y : X) : C.le x y ↔ C.gap x y = 0 := sub_eq_zero.symm

theorem le_of_inc {x y : X} (h : C.inc x y) : C.le x y :=
  le_antisymm (C.mono (C.join_le h (C.refl y))) (C.mono (C.right_join x y))

theorem v_mono {x y : X} (h : C.le x y) : C.v x ≤ C.v y :=
  (C.mono (C.left_join x y)).trans_eq h

private theorem le_of_sum {a b x x' y y' : X}
    (h : C.gap a b ≤ C.gap x x' + C.gap y y') (hx : C.le x x') (hy : C.le y y') : C.le a b := by
  rw [(C.le_iff_gap _ _).mp hx, (C.le_iff_gap _ _).mp hy, add_zero] at h
  exact (C.le_iff_gap _ _).mpr (le_antisymm h (C.gap_nonneg a b))

theorem le_trans {x y z : X} (h : C.le x y) (k : C.le y z) : C.le x z :=
  C.le_of_sum (C.gap_triangle x y z) h k

theorem le_join_mono {x x' y y' : X} (h : C.le x x') (k : C.le y y') :
    C.le (C.join x y) (C.join x' y') := C.le_of_sum (C.gap_join x x' y y') h k

theorem le_meet_mono {x x' y y' : X} (h : C.le x x') (k : C.le y y') :
    C.le (C.meet x y) (C.meet x' y') := C.le_of_sum (C.gap_meet x x' y y') h k

@[instance_reducible] def preorder : Preorder X where
  le := C.le
  le_refl x := C.le_of_inc (C.refl x)
  le_trans _ _ _ := C.le_trans

/-! ## Classes and their valuation -/

def Space :=
  letI := C.preorder
  Antisymmetrization X (· ≤ ·)

def point (x : X) : C.Space := Quotient.mk _ x

theorem point_surjective : Function.Surjective C.point := Quotient.mk_surjective

private def operation (f : X → X → X)
    (hf : ∀ {x x' y y' : X}, C.le x x' → C.le y y' → C.le (f x y) (f x' y')) :
    C.Space → C.Space → C.Space :=
  Quotient.lift₂ (fun x y => C.point (f x y))
    (fun _ _ _ _ h k => Quotient.sound ⟨hf h.1 k.1, hf h.2 k.2⟩)

instance : Lattice C.Space where
  __ := @instPartialOrderAntisymmetrization X C.preorder
  sup := C.operation C.join C.le_join_mono
  inf := C.operation C.meet C.le_meet_mono
  le_sup_left a b := Quotient.inductionOn₂ a b fun x y => C.le_of_inc (C.left_join x y)
  le_sup_right a b := Quotient.inductionOn₂ a b fun x y => C.le_of_inc (C.right_join x y)
  inf_le_left a b := Quotient.inductionOn₂ a b fun x y => C.le_of_inc (C.meet_left x y)
  inf_le_right a b := Quotient.inductionOn₂ a b fun x y => C.le_of_inc (C.meet_right x y)
  sup_le a b c := Quotient.inductionOn₃ a b c fun _ _ z h k =>
    C.le_trans (C.le_join_mono h k) (C.le_of_inc (C.join_le (C.refl z) (C.refl z)))
  le_inf a b c := Quotient.inductionOn₃ a b c fun z _ _ h k =>
    C.le_trans (C.le_of_inc (C.le_meet (C.refl z) (C.refl z))) (C.le_meet_mono h k)

@[simp] theorem point_le_point (x y : X) : C.point x ≤ C.point y ↔ C.le x y := Iff.rfl

theorem point_eq_point (x y : X) : C.point x = C.point y ↔ C.le x y ∧ C.le y x := Quotient.eq

theorem point_sup (x y : X) : C.point (C.join x y) = C.point x ⊔ C.point y := rfl
theorem point_inf (x y : X) : C.point (C.meet x y) = C.point x ⊓ C.point y := rfl

def value : C.Space → G := Quotient.lift C.v (fun _ _ h => le_antisymm (C.v_mono h.1) (C.v_mono h.2))

@[simp] theorem value_point (x : X) : C.value (C.point x) = C.v x := rfl

theorem value_add (a b : C.Space) : C.value (a ⊔ b) + C.value (a ⊓ b) = C.value a + C.value b :=
  Quotient.inductionOn₂ a b C.val

theorem value_mono : Monotone C.value := fun a b => Quotient.inductionOn₂ a b fun _ _ => C.v_mono

theorem le_iff_value (a b : C.Space) : a ≤ b ↔ C.value (a ⊔ b) = C.value b :=
  Quotient.inductionOn₂ a b fun _ _ => Iff.rfl

theorem eq_of_value_eq {a b : C.Space} (hab : a ≤ b) (h : C.value a = C.value b) : a = b :=
  le_antisymm hab ((C.le_iff_value b a).mpr (by rw [sup_of_le_left hab,h]))

theorem value_strictMono : StrictMono C.value := fun _ _ h =>
  lt_of_le_of_ne (C.value_mono h.le) (fun he => h.ne (C.eq_of_value_eq h.le he))

/-- Translate the valuation so it vanishes on a chosen class. -/
def normalized (o a : C.Space) : G := C.value a - C.value o

@[simp] theorem normalized_self (o : C.Space) : C.normalized o o = 0 := sub_self _

theorem normalized_strictMono (o : C.Space) : StrictMono (C.normalized o) :=
  fun _ _ h => sub_lt_sub_right (C.value_strictMono h) _

theorem normalized_add (o a b : C.Space) :
    C.normalized o (a ⊔ b) + C.normalized o (a ⊓ b) = C.normalized o a + C.normalized o b := by
  simp only [normalized, sub_add_sub_comm, C.value_add]

/-! ## Modularity -/

private theorem value_sup (a b : C.Space) :
    C.value (a ⊔ b) = C.value a + C.value b - C.value (a ⊓ b) :=
  eq_sub_of_add_eq (C.value_add a b)

private theorem value_inf (a b : C.Space) :
    C.value (a ⊓ b) = C.value a + C.value b - C.value (a ⊔ b) :=
  eq_sub_of_add_eq' (C.value_add a b)

instance : IsModularLattice C.Space where
  sup_inf_le_assoc_of_le {x} y {z} hxz := by
    have hl : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z :=
      le_inf (sup_le_sup_left inf_le_left _) (sup_le hxz inf_le_right)
    refine (C.eq_of_value_eq hl ?_).ge
    rw [C.value_sup x (y ⊓ z), C.value_inf y z, C.value_inf (x ⊔ y) z, C.value_sup x y,
      inf_left_comm x y z, inf_of_le_left hxz, inf_comm y x,
      sup_right_comm x y z, sup_of_le_right hxz, sup_comm z y]
    abel

end Calculus
end ZilberPink.Spectrum.Presentation
