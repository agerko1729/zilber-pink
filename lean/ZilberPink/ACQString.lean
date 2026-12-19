import ZilberPink.ACQHorizontal

/-!
# Shortening a nilpotent string by tensoring

For the difference Δ = A − 1 and a vector killed by
Δ to the power l+1, the pair (Δv, −l Av) is killed
by the l-th power of the new difference.
-/

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix HodgeSum

noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {H : ℂ → Mat r} {A : Mat r}

def liftShift (A : Mat r) := boxes A 0 A A

theorem Shift.tensor (h : Shift w a Q H A) :
    Shift (w+1) (label a) (polar Q) (fun z => elliptic z (H z)) (liftShift A) where
  horizontal z hz := elliptic_horizontal hz (h.horizontal z hz)
  shift z hz := by
    rw [h.shift z hz,elliptic,elliptic,double,double,liftShift,boxes_mul]
    simp only [one_smul,zero_mul,smul_zero,add_zero,mul_smul_comm,star_add,star_one,add_smul]
    rw [add_comm (z • _),add_comm (star z • _)]
  real := by
    have he (i j) := congrArg (fun T : Mat r => T i j) h.real
    simp only [map_apply] at he
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp [-Fin.natAdd_eq_addNat,liftShift,he]
  isometry u v := by
    simp only [liftShift,polar_pair,boxes_left,boxes_right,zero_mulVec,add_zero,← mulVec_add,h.isometry]
    simp only [pairing_eq_dotProduct,mulVec_add,dotProduct_add,add_dotProduct]
    abel

def diff (A : Mat r) (j : ℕ) (v : Vec r) := ((A-1)^j).mulVec v

@[simp] theorem diff_zero (A : Mat r) (v : Vec r) : diff A 0 v = v := by simp [diff]

theorem diff_succ (A : Mat r) (j : ℕ) (v : Vec r) :
    diff A (j+1) v = A.mulVec (diff A j v) - diff A j v := by
  unfold diff
  rw [pow_succ',← mulVec_mulVec,sub_mulVec,one_mulVec]

theorem diff_real (hA : A.map (starRingEnd ℂ) = A) {v : Vec r} (hv : star v = v) (j : ℕ) :
    star (diff A j v) = diff A j v := by
  induction j with
  | zero => simpa using hv
  | succ j ih => rw [diff_succ,star_sub,star_action hA,ih]

def shorten (A : Mat r) (l : ℕ) (v : Vec r) :=
  Fin.append (diff A 1 v) (-(l:ℂ) • A.mulVec v)

theorem shorten_real (hA : A.map (starRingEnd ℂ) = A) {v : Vec r} (hv : star v = v) (l : ℕ) :
    star (shorten A l v) = shorten A l v := by
  have he := diff_real hA hv 1
  have hh : star (-(l:ℂ) • A.mulVec v) = -(l:ℂ) • A.mulVec v := by simp [star_action hA,hv]
  apply ext_vec
  · change star (left (shorten A l v)) = left (shorten A l v)
    simpa only [shorten,left_append] using he
  change star (right (shorten A l v)) = right (shorten A l v)
  simpa only [shorten,right_append] using hh

theorem diff_shorten (A : Mat r) (l j : ℕ) (v : Vec r) :
    diff (liftShift A) j (shorten A l v) =
      Fin.append (diff A (j+1) v) (((j:ℂ)-(l:ℂ)) • A.mulVec (diff A j v)) := by
  induction j with
  | zero => simp [shorten]
  | succ j ih =>
    rw [diff_succ,ih]
    have hl (u v : Vec (r+r)) : left (u-v) = left u - left v := rfl
    have hr (u v : Vec (r+r)) : right (u-v) = right u - right v := rfl
    apply ext_vec
    · simp only [liftShift,hl,boxes_left,left_append,zero_mulVec,add_zero,← diff_succ]
    simp only [liftShift,hr,boxes_right,left_append,right_append,mulVec_smul,Nat.cast_add,Nat.cast_one]
    rw [diff_succ A j,mulVec_sub]
    module

theorem shorten_zero {v : Vec r} {l : ℕ} (h : diff A (l+1) v = 0) :
    diff (liftShift A) l (shorten A l v) = 0 := by
  rw [diff_shorten,h,sub_self,zero_smul]
  ext i
  induction i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]

end
end ZilberPink.Coordinates.WeightEstimate
