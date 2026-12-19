import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A bounded integral change in two coordinates

Reducing one Bézout coefficient modulo a primitive factor
bounds both coefficients and their inverse matrix.
-/

namespace ZilberPink.DyadicOrbit.ShortRows

structure Turn where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  det : a * d - b * c = 1

def Turn.size (T : Turn) : ℕ := T.a.natAbs + T.b.natAbs + T.c.natAbs + T.d.natAbs

def Turn.dual (T : Turn) : Turn := ⟨T.d,-T.c,-T.b,T.a,by linear_combination T.det⟩

theorem Turn.size_dual (T : Turn) : T.dual.size = T.size := by
  simp only [dual,size,Int.natAbs_neg]
  omega

private theorem factor_bound {g : ℤ} (hg : g ≠ 0) (a : ℤ) : a.natAbs ≤ (g*a).natAbs := by
  rw [Int.natAbs_mul]
  exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hg)

theorem exists_turn (x y : ℤ) (hx : x ≠ 0) :
    ∃ T : Turn, T.a*x + T.b*y ≠ 0 ∧ T.c*x + T.d*y = 0 ∧
      T.size ≤ 1 + 2*x.natAbs + y.natAbs + x.natAbs*y.natAbs := by
  let g : ℤ := x.gcd y
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left x y
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right x y
  change x = g * a at ha
  change y = g * b at hb
  have hg : g ≠ 0 := fun he => hx (by rw [ha,he,zero_mul])
  have hn : a ≠ 0 := fun he => hx (by rw [ha,he,mul_zero])
  let A := x.gcdA y
  let B := x.gcdB y
  have he : a*A + b*B = 1 := by
    apply mul_left_cancel₀ hg
    rw [mul_add,← mul_assoc,← mul_assoc,← ha,← hb,mul_one]
    exact (Int.gcd_eq_gcd_ab x y).symm
  let r := B % a
  let s := A + b * (B / a)
  have hd : s*a + r*b = 1 := by
    unfold s r
    linear_combination he + b * Int.emod_add_mul_ediv B a
  let T : Turn := ⟨s,r,-b,a,by simpa using hd⟩
  have ht : T.a*x + T.b*y = g := by
    change s*x + r*y = g
    rw [ha,hb]
    linear_combination g * hd
  refine ⟨T,ht.symm ▸ hg,?_,?_⟩
  · change -b*x + a*y = 0
    rw [ha,hb]
    ring
  have h₁ : a.natAbs ≤ x.natAbs := by rw [ha]; exact factor_bound hg a
  have h₂ : b.natAbs ≤ y.natAbs := by rw [hb]; exact factor_bound hg b
  have h₃ : r.natAbs ≤ x.natAbs := by
    have hpos : 0 ≤ r := Int.emod_nonneg _ hn
    have hle : r < |a| := Int.emod_lt_abs _ hn
    rw [← Int.natCast_natAbs] at hle
    omega
  have hs : s.natAbs ≤ 1 + x.natAbs * y.natAbs := by
    have hw : a*s = 1-r*b := by linear_combination hd
    refine (factor_bound hn s).trans ?_
    rw [hw]
    refine (Int.natAbs_sub_le _ _).trans ?_
    rw [Int.natAbs_one,Int.natAbs_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul h₃ h₂) _
  change s.natAbs + r.natAbs + (-b).natAbs + a.natAbs ≤ _
  rw [Int.natAbs_neg]
  omega

end ZilberPink.DyadicOrbit.ShortRows
