import ZilberPink.HeckeNullChart

/-!
# Cross ratios and their polynomial identity

Clearing denominators allows coincident points.
For triples distinct in each coordinate, the fourth
point is constrained by a nonsingular fractional map.
-/

namespace ZilberPink.Legendre.HeckeNull

open Set Filter Coordinates
open scoped Topology
noncomputable section

def cross (x y : Quad) : ℂ :=
  (x 0 - x 1) * (x 2 - x 3) * (y 0 - y 2) * (y 1 - y 3) -
    (y 0 - y 1) * (y 2 - y 3) * (x 0 - x 2) * (x 1 - x 3)

theorem cross_swap (x y : Quad) : cross x y = -cross y x := by unfold cross;ring

def Relates (M : Quad) (z w : ℂ) : Prop := w * denom M z = M 0*z + M 1

theorem Relates.denom_ne {M : Quad} {z w : ℂ} (h : Relates M z w) (hd : det M ≠ 0) : denom M z ≠ 0 := by
  intro he
  unfold Relates at h
  rw [he,mul_zero] at h
  unfold denom at he
  apply hd
  unfold det
  linear_combination M 0 * he + M 2 * h

theorem Relates.eq_eval {M : Quad} {z w : ℂ} (h : Relates M z w) (hd : det M ≠ 0) : w = eval M z :=
  (eq_div_iff (h.denom_ne hd)).mpr h

def reverse (M : Quad) : Quad := ![M 3,-M 1,-M 2,M 0]

theorem det_reverse (M : Quad) : det (reverse M) = det M := by simp [det,reverse];ring

theorem Relates.reverse {M : Quad} {z w : ℂ} (h : Relates M z w) : Relates (reverse M) w z := by
  change z * (-M 2 * w + M 0) = M 3*w + -M 1
  unfold Relates denom at h
  linear_combination -h

theorem eval_sub {M : Quad} {a b : ℂ} (ha : denom M a ≠ 0) (hb : denom M b ≠ 0) :
    eval M a - eval M b = det M * (a-b) / (denom M a * denom M b) := by
  unfold eval
  field_simp
  unfold denom det
  ring

theorem eval_cross {M x : Quad} (h : ∀ i, denom M (x i) ≠ 0) : cross x (eval M ∘ x) = 0 := by
  simp only [cross,Function.comp_apply,eval_sub (h _) (h _),div_eq_mul_inv,mul_inv_rev]
  ring

theorem relates_cross {M x y : Quad} (hd : det M ≠ 0) (h : ∀ i, Relates M (x i) (y i)) :
    cross x y = 0 := by
  rw [show y = eval M ∘ x from funext fun i => (h i).eq_eval hd]
  exact eval_cross (fun i => (h i).denom_ne hd)

theorem cross_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X Y : E → Quad} {z : E}
    (hX : ∀ i, AnalyticAt ℂ (fun s => X s i) z) (hY : ∀ i, AnalyticAt ℂ (fun s => Y s i) z) :
    AnalyticAt ℂ (fun t => cross (X t) (Y t)) z :=
  (((((hX 0).sub (hX 1)).mul ((hX 2).sub (hX 3))).mul ((hY 0).sub (hY 2))).mul ((hY 1).sub (hY 3))).sub
    (((((hY 0).sub (hY 1)).mul ((hY 2).sub (hY 3))).mul ((hX 0).sub (hX 2))).mul ((hX 1).sub (hX 3)))

def Distinct (a b c : ℂ) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

theorem interpolate {a b c u v w : ℂ} (h : Distinct a b c) (k : Distinct u v w) :
    ∃ M : Quad, det M ≠ 0 ∧ ∀ x y, cross ![a,b,c,x] ![u,v,w,y] = 0 → Relates M x y := by
  let A := (a-b)*(u-w)
  let B := (a-c)*(u-v)
  let M : Quad := ![B*w-A*v,A*c*v-B*b*w,B-A,A*c-B*b]
  have he : det M = A*B*(c-b)*(w-v) := by simp [det,M];ring
  refine ⟨M,?_,fun x y hn => ?_⟩
  · rw [he]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (sub_ne_zero.mpr h.1) (sub_ne_zero.mpr k.2.1))
      (mul_ne_zero (sub_ne_zero.mpr h.2.1) (sub_ne_zero.mpr k.1))) (sub_ne_zero.mpr h.2.2.symm)) (sub_ne_zero.mpr k.2.2.symm)
  change (a-b)*(c-x)*(u-w)*(v-y)-(u-v)*(w-y)*(a-c)*(b-x) = 0 at hn
  simp [Relates,denom,M,A,B]
  linear_combination -hn

end
end ZilberPink.Legendre.HeckeNull
