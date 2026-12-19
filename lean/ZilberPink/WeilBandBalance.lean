import ZilberPink.WeilBandConjugate
import ZilberPink.WeilBandSpectrum

/-! # Two complementary entry tests in the Hodge basis -/

namespace ZilberPink.Coordinates.WeilBand

open Matrix SplitLimit
noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {B : Mat r}

def maskLinear (a : Fin r → ℤ) (B : Mat r) (f : ℤ → ℂ) : Module.End ℂ (Mat r) where
  toFun := mask a B f
  map_add' X Y := by
    have he : Matrix.of (fun i j => f (a i - a j) * entries B (X+Y) i j) =
        Matrix.of (fun i j => f (a i - a j) * entries B X i j) +
        Matrix.of (fun i j => f (a i - a j) * entries B Y i j) := by
      ext i j
      simp only [of_apply,entries_add,Matrix.add_apply,mul_add]
    simp only [mask,he,mul_add,add_mul]
  map_smul' c X := by
    have he : Matrix.of (fun i j => f (a i - a j) * entries B (c • X) i j) =
        c • Matrix.of (fun i j => f (a i - a j) * entries B X i j) := by
      ext i j
      simp only [of_apply,entries_smul,Matrix.smul_apply,smul_eq_mul,mul_left_comm]
    simp only [mask,he,mul_smul_comm,smul_mul_assoc,RingHom.id_apply]

def down (k : ℤ) : ℂ := if k < 0 then 1 else 0

def up (k : ℤ) : ℂ := if 0 < k then 1 else 0

def balance (a : Fin r → ℤ) (B L : Mat r) : Module.End ℂ (Mat r) :=
  1 + (maskLinear a B down).comp (LinearMap.mulLeft ℂ (L-1)) +
    (maskLinear a B up).comp (LinearMap.mulLeft ℂ (bar L-1))

theorem balance_apply (a : Fin r → ℤ) (B L T : Mat r) :
    balance a B L T = T + mask a B down ((L-1)*T) + mask a B up ((bar L-1)*T) := rfl

structure Triangles (a : Fin r → ℤ) (B L T : Mat r) : Prop where
  upper : ∀ i j, a i < a j → entries B (L*T) i j = 0
  lower : ∀ i j, a j < a i → entries B (bar L*T) i j = 0

theorem triangles_of_eq (hB : B.det ≠ 0) {L T : Mat r} (h : balance a B L T = 1) :
    Triangles a B L T := by
  have he : entries B 1 = 1 := by rw [entries,mul_one,B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB)]
  have hh (i j) := congrArg (fun X => entries B X i j) h
  simp only [balance_apply,entries_add,Matrix.add_apply,entries_mask hB,sub_mul,one_mul,entries_sub,Matrix.sub_apply,he] at hh
  constructor
  · intro i j hj
    have hn : i ≠ j := fun he => hj.ne (congrArg a he)
    simpa [up,down,hj,hj.not_gt,hn] using hh i j
  intro i j hj
  have hn : i ≠ j := fun he => hj.ne' (congrArg a he)
  simpa [up,down,hj,hj.not_gt,hn] using hh i j

end
end ZilberPink.Coordinates.WeilBand
