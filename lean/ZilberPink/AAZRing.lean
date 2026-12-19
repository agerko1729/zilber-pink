import ZilberPink.ZLTests
import ZilberPink.HeightMinor

/-!
# Arithmetic operations on low test sequences

A common coefficient field for a fixed number of entries
and the minor estimate suffice. The degrees need not be fixed.
-/

namespace ZilberPink.Precision

open Filter MvPolynomial

variable {l : Filter ℕ} {u : ℕ → ℕ} {n : ℕ}
    {p q r s : ℕ → MvPolynomial (Fin n) ℂ}

theorem LowHeight.mul_sub_mul (hp : LowHeight l u p) (hq : LowHeight l u q)
    (hr : LowHeight l u r) (hs : LowHeight l u s) (hu : Tendsto u l atTop) :
    LowHeight l u (fun a => p a * q a - r a * s a) := by
  let A := fun a => !![p a, r a; s a, q a]
  have h : LowMatrix l u A := by
    apply lowMatrix_of_entries hu
    intro i j
    fin_cases i <;> fin_cases j <;> assumption
  apply lowHeight_congr (h.det hu)
  exact .of_forall fun a => Matrix.det_fin_two (A a)

theorem LowHeight.mul (hp : LowHeight l u p) (hq : LowHeight l u q) (hu : Tendsto u l atTop) :
    LowHeight l u (fun a => p a * q a) := by
  simpa only [zero_mul,sub_zero] using hp.mul_sub_mul hq (lowHeight_zero hu) (lowHeight_zero hu) hu

theorem LowHeight.sub (hp : LowHeight l u p) (hq : LowHeight l u q) (hu : Tendsto u l atTop) :
    LowHeight l u (fun a => p a - q a) := by
  simpa only [mul_one] using hp.mul_sub_mul (lowHeight_one hu) hq (lowHeight_one hu) hu

theorem LowHeight.add (hp : LowHeight l u p) (hq : LowHeight l u q) (hu : Tendsto u l atTop) :
    LowHeight l u (fun a => p a + q a) := by
  simpa only [zero_sub,sub_neg_eq_add] using hp.sub ((lowHeight_zero hu).sub hq hu) hu

theorem LowHeight.sum {ι : Type} (t : Finset ι) {p : ℕ → ι → MvPolynomial (Fin n) ℂ}
    (hp : ∀ i, LowHeight l u (fun a => p a i)) (hu : Tendsto u l atTop) :
    LowHeight l u (fun a => ∑ i ∈ t, p a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using lowHeight_zero (I := Fin n) hu
  | @insert i t hi ih => simpa only [Finset.sum_insert hi] using (hp i).add ih hu

end ZilberPink.Precision
