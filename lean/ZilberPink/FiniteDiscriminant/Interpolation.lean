import ZilberPink.FiniteDiscriminant.Arithmetic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import ZilberPink.EllipticPeriods.Trajectory

/-!
# Weighted exponential polynomials

The weight is a bound on both sides of a Laurent annulus.
We only need sums and products of finite exponentials and their
ordinary jets. There is no choice of a nonarchimedean norm.
-/

namespace ZilberPink.Schneider.Tate

noncomputable section

def tone (m : ℤ) (a z : ℂ) := a * Complex.exp (m*z)

theorem tone_mul (m n : ℤ) (a b : ℂ) : tone m a * tone n b = tone (m+n) (a*b) := by
  funext z
  simp only [Pi.mul_apply,tone,Int.cast_add,add_mul,Complex.exp_add]
  ring

theorem tone_jet (m : ℤ) (a : ℂ) (r : ℕ) : iteratedDeriv r (tone m a) 0 = a*(m:ℂ)^r := by
  unfold tone
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_cexp_const_mul]
  simp

inductive Band (d : Disk) (s : ℕ) (C : ℤ) : (ℂ → ℂ) → Prop
  | term (m : ℤ) {a : ℂ} (h : d.At (s*|m|-C) a) : Band d s C (tone m a)
  | add {f g} (hf : Band d s C f) (hg : Band d s C g) : Band d s C (f+g)

namespace Band
variable {d : Disk} {s : ℕ} {C D : ℤ} {f g : ℂ → ℂ}

theorem analytic (h : Band d s C f) (z : ℂ) : AnalyticAt ℂ f z := by
  induction h with
  | term m h => exact analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp
  | add _ _ hf hg => exact hf.add hg

theorem mono (h : Band d s C f) (he : C ≤ D) : Band d s D f := by
  induction h with
  | term m h => exact .term m (h.mono (by omega))
  | add _ _ hf hg => exact hf.add hg

theorem constant {a : ℂ} (h : d.At (-C) a) : Band d s C (fun _ => a) := by
  rw [show (fun _ : ℂ => a) = tone 0 a by funext z;simp [tone]]
  exact .term 0 (by simpa using h)

theorem zero : Band d s C 0 := constant (d.at_zero _)
theorem one : Band d s 0 1 := constant (d.at_of_mem d.V.one_mem)

theorem mul (h : Band d s C f) (h' : Band d s D g) : Band d s (C+D) (f*g) := by
  induction h with
  | add _ _ hf hg => rw [add_mul];exact hf.add hg
  | term m h =>
    induction h' with
    | add _ _ hf hg => rw [mul_add];exact hf.add hg
    | term n h' =>
      rw [tone_mul]
      refine .term _ ((h.mul h').mono ?_)
      linarith only [mul_le_mul_of_nonneg_left (abs_add_le m n) (Int.natCast_nonneg s)]

theorem pow (h : Band d s C f) (n : ℕ) : Band d s (C*n) (f^n) := by
  induction n with
  | zero => simpa using (one (d:=d) (s:=s))
  | succ n ih => rw [pow_succ,Nat.cast_add,Nat.cast_one,mul_add,mul_one]; exact ih.mul h

theorem scale (h : Band d s C f) {a : ℂ} (ha : a ∈ d.V) : Band d s C (fun z => a*f z) := by
  have h' := (constant (C:=0) (d.at_of_mem ha)).mul h
  rwa [zero_add] at h'

theorem sum {I : Type*} {T : Finset I} {F : I → ℂ → ℂ} (h : ∀ i ∈ T, Band d s C (F i)) :
    Band d s C (fun z => ∑ i ∈ T, F i z) := by
  classical
  induction T using Finset.induction with
  | empty => exact zero
  | insert a T ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem jet (h : Band d s C f) (n : ℕ) : d.At (-C) (iteratedDeriv n f 0) := by
  induction h with
  | term m h =>
    rw [tone_jet]
    exact (h.mul ((d.at_int m).pow n)).mono (by have := mul_nonneg (Int.natCast_nonneg s) (abs_nonneg m); omega)
  | add hf hg ih ih' =>
    rw [iteratedDeriv_add (hf.analytic _).contDiffAt (hg.analytic _).contDiffAt]
    exact ih.add ih'

end Band
end
end ZilberPink.Schneider.Tate

/-!
# Annular interpolation

Modulo a prescribed power of the parameter, all but a short
interval of integral frequencies disappear. A monic polynomial
vanishing on that interval gives an integral recurrence on the
ordinary jets, without any factorial denominators.
-/

namespace ZilberPink.Schneider.Tate

open Polynomial
noncomputable section

private def action (P : Polynomial ℤ) (f : ℂ → ℂ) :=
  ∑ j ∈ Finset.range (P.natDegree+1), (P.coeff j : ℂ)*iteratedDeriv j f 0

private theorem action_tone (P : Polynomial ℤ) (m : ℤ) (a : ℂ) :
    action P (tone m a) = (P.eval m:ℤ)*a := by
  unfold action
  rw [eval_eq_sum_range,Int.cast_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tone_jet,Int.cast_mul,Int.cast_pow]
  ring

variable {d : Disk} {s : ℕ} {C k : ℤ} {f : ℂ → ℂ}

private theorem eliminate (P : Polynomial ℤ) (h : Band d s C f)
    (hp : ∀ j : ℤ, P.eval j = 0 ∨ k ≤ (s:ℤ)*|j|-C) : d.At k (action P f) := by
  induction h with
  | term m h =>
    rw [action_tone]
    rcases hp m with e|e
    · rw [e,Int.cast_zero,zero_mul]; exact d.at_zero _
    exact (h.mono e).scale (intCast_mem d.V.toSubring _)
  | add hf hg ih ih' =>
    unfold action
    simp only [iteratedDeriv_add (hf.analytic _).contDiffAt (hg.analytic _).contDiffAt,
      mul_add,Finset.sum_add_distrib]
    exact ih.add ih'

theorem Band.interpolate (h : Band d s C f) {r : ℕ}
    (hc : 2*(C+k) ≤ (s:ℤ)*r) (hz : ∀ j < r, d.At k (iteratedDeriv j f 0)) :
    d.At k (iteratedDeriv r f 0) := by
  let m (i : ℕ) := (i:ℤ) - (r:ℤ)/2
  let P := ∏ i ∈ Finset.range r, (X-Polynomial.C (m i))
  have hm : P.Monic := monic_prod_X_sub_C _ _
  have hd : P.natDegree = r := by simp only [P,natDegree_finsetProd_X_sub_C_eq_card,Finset.card_range]
  have he : ∀ j : ℤ, P.eval j = 0 ∨ k ≤ s*|j|-C := by
    intro j
    by_cases hj : (r:ℤ) ≤ 2*|j|
    · right
      linarith only [hc,mul_le_mul_of_nonneg_left hj (Int.natCast_nonneg s)]
    left
    have h₁ := le_abs_self j
    have h₂ := neg_le_abs j
    let i := (j+(r:ℤ)/2).toNat
    have hi : i < r := by unfold i;omega
    have hv : m i = j := by unfold m i;omega
    change (evalRingHom j) P = 0
    unfold P
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by simp [hv])
  have hu := eliminate P h he
  have hv : P.coeff r = 1 := hd ▸ hm
  rw [action,hd,Finset.sum_range_succ,hv,Int.cast_one,one_mul] at hu
  have ht : d.At k (∑ j ∈ Finset.range r, (P.coeff j : ℂ)*iteratedDeriv j f 0) :=
    Disk.At.sum fun j hj => (hz j (Finset.mem_range.mp hj)).scale (intCast_mem d.V.toSubring _)
  simpa only [add_sub_cancel_left] using hu.sub ht

end
end ZilberPink.Schneider.Tate

namespace ZilberPink.Schneider.Tate

open RatioLog ExpPeriod
noncomputable section

def termFn {L : ℕ} (N B : ℂ → ℂ) (i : Grid L) (z : ℂ) : ℂ :=
  Complex.exp z ^ i.1.val * N z ^ i.2.val * B z ^ (L-i.2.val)

def convolution {L : ℕ} (N B : ℂ → ℂ) (A : ℂ) (i : Grid L) (r : ℕ) : ℂ :=
  ∑ v ∈ Finset.range (r+1), (r.choose v : ℂ)*iteratedDeriv (r-v) (fun z => B z ^ L) 0 *
    B 0^(r-v) * ExpPeriod.datum (B 0) A 1 1 (B 0) (N 0) 0 v i

structure Packet (d : Disk) (p l : ℕ) (ν x h : ℂ) where
  N : ℂ → ℂ
  B : ℂ → ℂ
  A : ℂ
  numer : ∀ s : ℕ, Band d s (2*((s:ℤ)+1)^2) N
  denom : ∀ s : ℕ, Band d s (2*((s:ℤ)+1)^2) B
  numer_int : Band d 0 0 N
  denom_int : Band d 0 0 B
  intA : A ∈ d.V
  ne : B 0 ≠ 0
  inv : d.At (-(l:ℤ)) (B 0)⁻¹
  nonzero : ν ≠ 0
  freq : d.At (-(l:ℤ)) ν⁻¹
  x_close : d.At p (N 0 - B 0 * ν^2*x)
  h_close : d.At p (A - (B 0)^2 * ν^4*h)
  jets : ∀ {L : ℕ} (i : Grid L) (r : ℕ), d.At p
    ((B 0)^(r+2*L) * iteratedDeriv r (termFn N B i) 0 - convolution N B A i r)

def bottom (a b : ℂ) := 12*a^2*b^2

def top (a b c x y z : ℂ) :=
  12*a^2*(y^2-z*x)+(4*a*c-3*b^2)*x^2

def accel (N B : ℂ → ℂ) :=
  iteratedDeriv 2 N 0 * B 0 - N 0 * iteratedDeriv 2 B 0 - 6 * (N 0)^2

end
end ZilberPink.Schneider.Tate
