import ZilberPink.WeierstrassPreparation

/-!
# Translating and depressing a monic polynomial of analytic coefficients
-/

namespace ZilberPink.ComplexGerms.Resolution

open Set Function Filter Coordinates
open scoped Topology
noncomputable section

open Weierstrass
variable {m : ℕ}

theorem monic_step (c : Vec (m+1)) (z : ℂ) : monic c z = c 0 + z * monic (Fin.tail c) z := by
  rw [monic,lower_succ,monic,pow_succ']
  ring

theorem lower_lin (c b : Vec m) (z u : ℂ) :
    lower (c + u • b) z = lower c z + u * lower b z := by
  simp only [lower,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

theorem lower_snoc (c : Vec m) (z : ℂ) : lower (Fin.snoc c 1) z = monic c z := by
  simp only [lower,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc,Fin.val_last,one_mul,monic]

def shift : {m : ℕ} → Vec m → ℂ → Vec m
  | 0,_,_ => 0
  | _+1,c,z => let b := shift (Fin.tail c) z
               Fin.cons (c 0) b + z • Fin.snoc b 1

theorem shift_zero (c : Vec m) : shift c 0 = c := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih => rw [shift,ih,zero_smul,add_zero,Fin.cons_self_tail]

theorem monic_shift (c : Vec m) (z w : ℂ) : monic (shift c z) w = monic c (w+z) := by
  induction m with
  | zero => simp [monic,lower]
  | succ m ih =>
    rw [monic_step c,← ih,shift,monic,lower_lin,lower_snoc,lower_succ,Fin.cons_zero,Fin.tail_cons,monic,pow_succ']
    ring

theorem shift_last (c : Vec (m+1)) (z : ℂ) :
    shift c z (Fin.last m) = c (Fin.last m) + (m+1 : ℕ) * z := by
  induction m with
  | zero => simp [shift]
  | succ m ih =>
    rw [shift,Pi.add_apply,Pi.smul_apply,Fin.snoc_last,smul_eq_mul,mul_one,
      show Fin.last (m+1) = (Fin.last m).succ from rfl,Fin.cons_succ,ih]
    simp only [Fin.tail,Nat.cast_add,Nat.cast_one]
    ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}

theorem analytic_shift {c : E → Vec m} {z : E → ℂ} (hc : AnalyticAt ℂ c x) (hz : AnalyticAt ℂ z x) :
    AnalyticAt ℂ (fun y => shift (c y) (z y)) x := by
  induction m with
  | zero => exact analyticAt_const
  | succ m ih =>
    have hb : AnalyticAt ℂ (fun y => shift (Fin.tail (c y)) (z y)) x :=
      ih (analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp hc i.succ)
    simp only [shift]
    refine AnalyticAt.fun_add ?_ (hz.smul ?_)
    · refine analyticAt_pi_iff.mpr fun i => ?_
      cases i using Fin.cases
      · exact analyticAt_pi_iff.mp hc 0
      · exact analyticAt_pi_iff.mp hb _
    refine analyticAt_pi_iff.mpr fun i => ?_
    cases i using Fin.lastCases
    · simp only [Fin.snoc_last]; exact analyticAt_const
    · simp only [Fin.snoc_castSucc]; exact analyticAt_pi_iff.mp hb _

theorem analytic_monic {c : E → Vec m} {z : E → ℂ} (hc : AnalyticAt ℂ c x) (hz : AnalyticAt ℂ z x) :
    AnalyticAt ℂ (fun y => monic (c y) (z y)) x := by
  exact (Finset.analyticAt_fun_sum _ fun i _ => (analyticAt_pi_iff.mp hc i).fun_mul (hz.fun_pow _)).fun_add
    (hz.fun_pow _)

theorem zero_of_large_order (c : Vec m) (h : (m : ℕ∞) ≤ analyticOrderAt (monic c) 0) : c = 0 := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    have ha : AnalyticAt ℂ (monic c) 0 := analytic_monic analyticAt_const analyticAt_id
    have ht : AnalyticAt ℂ (monic (Fin.tail c)) 0 := analytic_monic analyticAt_const analyticAt_id
    have h₀ : c 0 = 0 := by
      by_contra hn
      have hh : monic c 0 ≠ 0 := by simpa [monic_step] using hn
      rw [ha.analyticOrderAt_eq_zero.mpr hh] at h
      simp at h
    have he : monic c = id * monic (Fin.tail c) := funext fun z => by simp [monic_step,h₀]
    rw [he,analyticOrderAt_mul analyticAt_id ht,analyticOrderAt_id,Nat.cast_add,Nat.cast_one,add_comm (m:ℕ∞)] at h
    have hk : Fin.tail c = 0 := ih _ ((ENat.add_le_add_iff_left (by simp)).mp h)
    exact funext (Fin.cases h₀ (fun i => congrFun hk i))

theorem small_order (c : Vec (m+1)) (hc : c ≠ 0) (h₀ : c (Fin.last m) = 0) (z : ℂ) :
    analyticOrderAt (fun t => monic c (t+z)) 0 < (m+1 : ℕ) := by
  by_contra! h
  rw [← show monic (shift c z) = _ from funext (monic_shift c z)] at h
  have he := zero_of_large_order _ h
  have hh := congrFun he (Fin.last m)
  rw [shift_last,h₀,zero_add,Pi.zero_apply] at hh
  have hn : ((m+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [(mul_eq_zero.mp hh).resolve_left hn,shift_zero] at he
  exact hc he

end
end ZilberPink.ComplexGerms.Resolution
