import ZilberPink.ACJPacking
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Boxes of unread digits in a product of cyclic groups

The moduli and the numbers of unread choices may vary
between coordinates. The literal reading is represented
by the lower corner of the box of labels with those digits.
-/

namespace ZilberPink.DyadicOrbit.Readings

open Set
noncomputable section

variable {ι : Type} (M L : ι → ℕ)

abbrev Labels := (i : ι) → ZMod (M i)

def box : Set (Labels M) := {x | ∀ i, (x i).val < L i}

def literal (x : Labels M) : Labels M :=
  fun i => ((x i).val / L i * L i : ℕ)

variable [∀ i, NeZero (M i)]

theorem literal_eq_iff {x y : Labels M} (hp : ∀ i, 0 < L i) :
    literal M L x = literal M L y ↔ ∀ i, (x i).val / L i = (y i).val / L i := by
  have hv (x : Labels M) (i : ι) :
      (literal M L x i).val = (x i).val / L i * L i :=
    ZMod.val_natCast_of_lt ((Nat.div_mul_le_self _ _).trans_lt (ZMod.val_lt _))
  constructor
  · intro h i
    have ht := congrArg ZMod.val (congrFun h i)
    rw [hv,hv] at ht
    exact Nat.eq_of_mul_eq_mul_right (hp i) ht
  · intro h
    exact funext fun i => by unfold literal; rw [h]

omit [∀ i, NeZero (M i)] in
theorem zero_mem_box (hp : ∀ i, 0 < L i) : 0 ∈ box M L := by
  intro i
  simpa using hp i

theorem literal_packed (hp : ∀ i, 0 < L i) (hd : ∀ i, L i ∣ M i) :
    Packed (box M L) (literal M L) := by
  have hl (i : ι) : L i ≤ M i := Nat.le_of_dvd (NeZero.pos _) (hd i)
  constructor
  · rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ x hx y hy he
    have hxy : x = y := by
      funext i
      let f := ZMod.castHom (hd i) (ZMod (L i))
      have ht (w : Labels M) : f (literal M L w i) = 0 := by
        rw [literal,map_natCast,Nat.cast_mul,ZMod.natCast_self,mul_zero]
      have ha := congrArg f (congrFun he i)
      simp only [Pi.add_apply,map_add,ht,zero_add] at ha
      rw [← ZMod.natCast_zmod_val (x i),← ZMod.natCast_zmod_val (y i),map_natCast,map_natCast] at ha
      have he' := congrArg ZMod.val ha
      rw [ZMod.val_natCast_of_lt (hx i),ZMod.val_natCast_of_lt (hy i)] at he'
      exact (ZMod.val_injective _) he'
    rw [hxy] at he
    exact add_right_cancel he
  · intro x
    let z : Labels M := fun i => ((x i).val % L i : ℕ)
    have hz : z ∈ box M L := by
      intro i
      have hlt := Nat.mod_lt (x i).val (hp i)
      unfold z
      rw [ZMod.val_natCast_of_lt (hlt.trans_le (hl i))]
      exact hlt
    refine ⟨z,hz,0,zero_mem_box M L hp,?_⟩
    rw [sub_zero]
    funext i
    unfold z
    rw [Pi.add_apply,literal,← Nat.cast_add,Nat.div_add_mod',ZMod.natCast_zmod_val]

end

end ZilberPink.DyadicOrbit.Readings
