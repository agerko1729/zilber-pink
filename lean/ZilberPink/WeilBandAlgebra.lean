import ZilberPink.WeilBandLimits

/-! # Multiplication preserves the rescaled commutator estimates -/

namespace ZilberPink.Coordinates.WeilBand

open Filter Matrix SplitLimit
open scoped Topology

noncomputable section

variable {r : ℕ}

abbrev Scale (r : ℕ) := ℕ → RationalChange r

def recover (g : Scale r) (A : Family r) : Family r := fun n => (g n).v * A n * (g n).l

def Good (g : Scale r) (N : Mat r) : ℕ → Family r → Prop
  | 0, A => Limit (recover g A)
  | k+1, A => Limit (recover g A) ∧ Good g N k (ad N A)

def Band (g : Scale r) (N : Mat r) (A : Family r) := ∀ k, Good g N k A

variable (g : Scale r) (A B : Family r) (N : Mat r)

theorem recover_add : recover g (A+B) = recover g A + recover g B := by
  funext n; simp [recover,mul_add,add_mul]

theorem recover_sub : recover g (A-B) = recover g A - recover g B := by
  funext n; simp [recover,mul_sub,sub_mul]

theorem recover_mul : recover g (A*B) = recover g A * recover g B := by
  funext n
  simp only [recover,Pi.mul_apply,mul_assoc,← mul_assoc (g n).l (g n).v,(g n).lv,one_mul]

theorem recover_scale (c : ℕ → ℂ) :
    recover g (fun n => c n • A n) = fun n => c n • recover g A n := by
  funext n; simp [recover]

theorem band_zero : Band g N 0 := by
  have h : Limit (recover g 0) := by
    rw [show recover g 0 = fun _ => 0 by funext n; simp [recover]]
    exact limit_const _
  intro k
  induction k with
  | zero => exact h
  | succ k ih => exact ⟨h,by rwa [show ad N 0 = 0 by funext n; simp [ad,SplitLimit.comm]]⟩

variable {g N A B} {k : ℕ}

theorem Band.limit (h : Band g N A) : Limit (recover g A) := h 0

theorem Band.deriv (h : Band g N A) : Band g N (ad N A) := fun k => (h (k+1)).2

theorem band_commuting (h : Limit (recover g A)) (he : ∀ n, Commute N (A n)) : Band g N A := by
  have hd : ad N A = 0 := funext fun n => sub_eq_zero.mpr (he n)
  intro k
  cases k with
  | zero => exact h
  | succ k => exact ⟨h,hd.symm ▸ band_zero g N k⟩

theorem band_one (g : Scale r) (N : Mat r) : Band g N 1 := by
  apply band_commuting _ (fun _ => Commute.one_right _)
  rw [show recover g (fun _ => 1) = fun _ => 1 by funext n; simp [recover,(g n).vl]]
  exact limit_const _

theorem Good.add (ha : Good g N k A) (hb : Good g N k B) : Good g N k (A+B) := by
  induction k generalizing A B with
  | zero => rw [Good,recover_add];exact Limit.add ha hb
  | succ k ih => rw [Good,recover_add,ad_add];exact ⟨ha.1.add hb.1,ih ha.2 hb.2⟩

theorem Good.scale {c : ℕ → ℂ} (hc : Limit c) (ha : Good g N k A) : Good g N k (fun n => c n • A n) := by
  induction k generalizing A with
  | zero => rw [Good,recover_scale];exact hc.scale ha
  | succ k ih => rw [Good,recover_scale,ad_scale];exact ⟨hc.scale ha.1,ih ha.2⟩

theorem Band.add (ha : Band g N A) (hb : Band g N B) : Band g N (A+B) := fun k => (ha k).add (hb k)

theorem Band.scale {c : ℕ → ℂ} (ha : Band g N A) (hc : Limit c) : Band g N (fun n => c n • A n) :=
  fun k => Good.scale hc (ha k)

theorem Band.smul (ha : Band g N A) (c : ℂ) : Band g N (c • A) := ha.scale (limit_const c)

theorem Band.sub (ha : Band g N A) (hb : Band g N B) : Band g N (A-B) := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ B]
  exact ha.add (hb.smul _)

theorem Band.mul (ha : Band g N A) (hb : Band g N B) : Band g N (A*B) := by
  intro k
  induction k generalizing A B with
  | zero => rw [Good,recover_mul];exact ha.limit.mul hb.limit
  | succ k ih =>
    rw [Good,recover_mul,ad_mul]
    exact ⟨ha.limit.mul hb.limit,(ih ha.deriv hb).add (ih ha hb.deriv)⟩

theorem Band.sum {ι : Type*} (F : Finset ι) (A : ι → Family r) (h : ∀ i ∈ F, Band g N (A i)) :
    Band g N (∑ i ∈ F, A i) := by
  exact Finset.sum_induction _ _ (fun _ _ => Band.add) (band_zero g N) h

end
end ZilberPink.Coordinates.WeilBand
