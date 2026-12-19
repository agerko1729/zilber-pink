import ZilberPink.QTPoly
import ZilberPink.QTTrajectory

/-!
# Arithmetic cost of iterated directional derivatives

Fix a budget for the field, the starting point, the initial
polynomial, and the number of derivatives. The resulting
exponent in the lower bound is polynomial in this budget.
-/

namespace ZilberPink.Separation

open MvPolynomial

variable {n : ℕ} {A : PolyField n} {p : MvPolynomial (Fin n) ℂ}
  {L : CoeffField} {N M B : ℕ}

def stepDegree (B : ℕ) := (B+1)*B

def stepHeight (B v : ℕ) := B + v*(3*B + stepDegree B)

def derivativeCost (n B : ℕ) :=
  B + (B + B*(B+stepDegree B) + (stepHeight B B + B*stepDegree B + (stepDegree B+1)^n))*B+1

theorem lieIter_degree (hp : p.totalDegree ≤ B) (hd : ∀ i, (A i).totalDegree ≤ B) (v : ℕ) :
    (lieIter A p v).totalDegree ≤ (v+1)*B := by
  induction v with
  | zero => simpa [lieIter] using hp
  | succ v ih =>
    rw [lieIter,lieDerivative]
    apply totalDegree_finsetSum_le
    intro i _
    refine (totalDegree_mul _ _).trans ?_
    calc
      _ ≤ B + (v+1)*B := Nat.add_le_add (hd i) ((Precision.totalDegree_pderiv_le _ _).trans ih)
      _ = _ := by ring

theorem lieIter_clear (hn : n ≤ B) (hp : ClearPoly L N B p) (hd : p.totalDegree ≤ B)
    (hA : ∀ i, ClearPoly L M B (A i)) (hD : ∀ i, (A i).totalDegree ≤ B)
    (hS : ∀ i, (A i).support.card ≤ B) {v : ℕ} (hv : v ≤ B) :
    ClearPoly L (N*M^v) (stepHeight B v) (lieIter A p v) := by
  induction v with
  | zero => simpa [lieIter,stepHeight] using hp
  | succ v ih =>
    have hb : (lieIter A p v).totalDegree ≤ stepDegree B :=
      (lieIter_degree hd hD v).trans (Nat.mul_le_mul_right _ (by omega))
    have ht (i : Fin n) : ClearPoly L (N*M^(v+1)) (stepHeight B v + 2*B + stepDegree B)
        (A i * pderiv i (lieIter A p v)) := by
      have hg := (hA i).mul ((ih (by omega)).partialDerivative hb i)
      rw [show M * (N * M^v) = N * M^(v+1) by ring] at hg
      exact hg.mono (by have hh := hS i; omega)
    have hg := ClearPoly.sum Finset.univ fun i _ => ht i
    rw [Finset.card_univ,Fintype.card_fin] at hg
    refine hg.mono ?_
    simp only [stepHeight,Nat.succ_mul]
    omega

theorem lieIter_lower [NumberField L] {x : Fin n → ℂ}
    (hn : n ≤ B) (hr : Module.finrank ℚ L ≤ B)
    (hN : 0 < N) (hN' : N ≤ 2^B) (hM : 0 < M) (hM' : M ≤ 2^B)
    (hp : ClearPoly L N B p) (hd : p.totalDegree ≤ B)
    (hA : ∀ i, ClearPoly L M B (A i)) (hD : ∀ i, (A i).totalDegree ≤ B)
    (hS : ∀ i, (A i).support.card ≤ B) (hx : ∀ i, Clear L M B (x i))
    {v : ℕ} (hv : v ≤ B) (he : eval x (lieIter A p v) ≠ 0) :
    (2 : ℝ)⁻¹ ^ derivativeCost n B ≤ ‖eval x (lieIter A p v)‖ := by
  let q := lieIter A p v
  let T := stepDegree B
  have hq : q.totalDegree ≤ T := (lieIter_degree hd hD v).trans (Nat.mul_le_mul_right _ (by omega))
  have hs : q.support.card ≤ (T+1)^n := by
    refine (Precision.support_card_bound q).trans ?_
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_left (by omega) _
  have hh : stepHeight B v ≤ stepHeight B B := by unfold stepHeight; gcongr
  have hc := ((lieIter_clear hn hp hd hA hD hS hv).mono hh).value hx hq
  have hj : Clear L (N*M^v*M^T) (stepHeight B B+B*T+(T+1)^n) (eval x q) :=
    hc.mono (Nat.add_le_add_left hs _)
  have hb : N*M^v*M^T ≤ 2^(B+B*(B+T)) := calc
    _ = N*M^(v+T) := by rw [pow_add, mul_assoc]
    _ ≤ 2^B * (2^B)^(B+T) := Nat.mul_le_mul hN'
      ((Nat.pow_le_pow_left hM' _).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
    _ = _ := by rw [← pow_mul, ← pow_add]
  exact hj.lower he (by positivity) hb hr

private theorem factorial_le {v B : ℕ} (h : v ≤ B) : (v.factorial : ℝ) ≤ (2 : ℝ)^(B*B) := by
  have hf : v.factorial ≤ 2^(B*B) := calc
    _ ≤ v^v := Nat.factorial_le_pow v
    _ ≤ (2^B)^v := Nat.pow_le_pow_left (h.trans Nat.lt_two_pow_self.le) _
    _ ≤ (2^B)^B := Nat.pow_le_pow_right (by positivity) h
    _ = _ := (pow_mul ..).symm
  exact_mod_cast hf

theorem factorial_lower {z : ℂ} {v B C : ℕ} (h : v ≤ B) (hz : (2 : ℝ)⁻¹ ^ C ≤ ‖z‖) :
    v.factorial * (2 : ℝ)⁻¹ ^ (B*B+C) ≤ ‖z‖ := calc
  _ ≤ (2 : ℝ)^(B*B) * (2 : ℝ)⁻¹ ^ (B*B+C) :=
    mul_le_mul_of_nonneg_right (factorial_le h) (by positivity)
  _ = (2 : ℝ)⁻¹ ^ C := by simp [pow_add, inv_pow]
  _ ≤ _ := hz

end ZilberPink.Separation
