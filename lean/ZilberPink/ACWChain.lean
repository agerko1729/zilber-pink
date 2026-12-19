import ZilberPink.ACWMoment
import ZilberPink.ACVGrades

/-!
# Equality along a Jordan chain

The commutator identity gives a nonnegative error at
each weight. A positive error would propagate to the
end, where both the coefficient and the vector vanish.
-/

namespace ZilberPink.Coordinates.SplitLimit

open Matrix WeightEstimate Set
open scoped ComplexOrder

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B N Y : Mat r}

def coeff (l j : ℕ) : ℝ := (j:ℝ) * ((l:ℝ) + 1 - j)

theorem coeff_pos {l j : ℕ} (h : 0 < j) (hj : j ≤ l) : 0 < coeff l j := by
  unfold coeff
  have hh : (j:ℝ) ≤ l := Nat.cast_le.mpr hj
  exact mul_pos (Nat.cast_pos.mpr h) (by linarith)

theorem coeff_diff (l j : ℕ) : coeff l (j+1) - coeff l j = l - 2*(j:ℝ) := by
  simp only [coeff,Nat.cast_add,Nat.cast_one]
  ring

theorem chain_equality (l : ℕ) (d e : ℕ → ℝ) (hl : d (l+1) = 0)
    (hn : ∀ j ≤ l, 0 ≤ e j) (he : ∀ j ≤ l, e j = d (j+1) - coeff l j * d j) (j : ℕ) (hj : j ≤ l) :
    e j = 0 := by
  have hh (k) (hk : k ≤ l) : 0 ≤ coeff l k * d k := by
    induction k with
    | zero => simp [coeff]
    | succ k ih =>
      have ha := he k (by omega)
      have hb := hn k (by omega)
      exact mul_nonneg (coeff_pos (by omega) hk).le (by linarith only [ha,hb,ih (by omega)])
  by_contra hne
  have hj' := lt_of_le_of_ne (hn j hj) (Ne.symm hne)
  have hp (k) (hk : j+1 ≤ k) : k ≤ l+1 → 0 < d k := by
    induction k,hk using Nat.le_induction with
    | base =>
      intro _
      linarith only [hh j hj,he j hj,hj']
    | succ k hk ih =>
      intro hv
      have hk' : k ≤ l := by omega
      have ht := mul_pos (coeff_pos (by omega) hk') (ih (by omega))
      linarith only [ht,hn k hk',he k hk']
  have hf := hp (l+1) (by omega) le_rfl
  rw [hl] at hf
  exact lt_irrefl _ hf

theorem inner_scale_left {H : Mat r} (hH : H.IsHermitian) (u v : Vec r) (c : ℝ) :
    innerR H ((c:ℂ) • v) u = c * innerR H v u := by
  rw [inner_comm hH,inner_scale,inner_comm hH u v]

def deviation (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (B N Y : Mat r) (u t : Vec r) (k c : ℝ) : ℝ :=
  let H := weilForm w a Q B
  let y := (sharp w a B Y).mulVec u - (k:ℂ) • u
  let n := (sharp w a B N).mulVec u - (c:ℂ) • t
  innerR H y y / 4 + innerR H n n

variable (h : Relations w a Q B N Y) (u t : Vec r) (k c : ℝ)
include h

theorem Relations.deviation_nonneg : 0 ≤ deviation w a Q B N Y u t k c :=
  add_nonneg (div_nonneg (inner_nonneg (pos h.pol) _) (by norm_num))
    (inner_nonneg (pos h.pol) _)

theorem Relations.deviation_eq (hy : Y.mulVec u = (k:ℂ) • u) (hn : c = 0 ∨ N.mulVec t = u) :
    let H := weilForm w a Q B
    deviation w a Q B N Y u t k c =
      innerR H (N.mulVec u) (N.mulVec u) - (k+2*c)*innerR H u u + c^2*innerR H t t := by
  have he := h.balance_real u
  have ho := (pos h.pol).1
  dsimp only at he ⊢
  rw [hy,inner_scale_left ho,inner_scale] at he
  unfold deviation
  dsimp only
  rw [inner_sq_sub ho,inner_sq_sub ho,← sharp_adjoint h.pol h.y u u,hy,inner_scale_left ho,← sharp_adjoint h.pol h.n t u]
  rcases hn with rfl | hn
  · linear_combination he / 4
  rw [hn]
  linear_combination he / 4

theorem Relations.sharp_of_zero (hz : deviation w a Q B N Y u t k c = 0) :
    (sharp w a B Y).mulVec u = (k:ℂ) • u ∧ (sharp w a B N).mulVec u = (c:ℂ) • t := by
  have hp := pos h.pol
  have hy := inner_nonneg hp ((sharp w a B Y).mulVec u - (k:ℂ) • u)
  have hn := inner_nonneg hp ((sharp w a B N).mulVec u - (c:ℂ) • t)
  unfold deviation at hz
  dsimp only at hz
  constructor <;> apply sub_eq_zero.mp <;> apply inner_eq_zero hp <;> linarith only [hz,hy,hn]

end
end ZilberPink.Coordinates.SplitLimit
