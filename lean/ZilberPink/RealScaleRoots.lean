import ZilberPink.RealScaleRing
import ZilberPink.HeightPartial

/-!
# Lifting a simple polynomial root from the quotient of moderate sequences
-/

namespace ZilberPink.Precision.RealScale

open Function Set Filter
open scoped Topology
noncomputable section

namespace Data
variable (D : Data)

open Polynomial
variable {D} {f : Polynomial D.R} {x y : D.R}

theorem reduce_eval_eq (h : D.reduce x = D.reduce y) (p : Polynomial D.R) :
    D.reduce (p.eval x) = D.reduce (p.eval y) := by
  rw [←eval_map_apply,←eval_map_apply,h]

theorem exists_close_root (hl : D.reduce f.leadingCoeff ≠ 0) (hz : D.reduce (f.eval x) = 0) :
    ∃ y : D.R, D.reduce y = D.reduce x ∧ ∀ᶠ n in (D.L : Filter ℕ), D.coord n (f.eval y) = 0 := by
  let p := fun n => f.map (D.coord n)
  have hd : Subpower D.L (fun n => (p n).natDegree) D.u := by
    intro k
    filter_upwards [subpower_const D.good.2 f.natDegree k] with n hn
    exact (Nat.pow_le_pow_left natDegree_map_le k).trans hn
  have hc : ¬Negligible D.L D.u D.g (fun n => (p n).leadingCoeff) := by
    intro h
    apply hl
    apply (D.reduce_zero _).mpr
    exact h.congr ((D.coord_ne hl).mono fun n hn => leadingCoeff_map_of_leadingCoeff_ne_zero _ hn)
  have he : Negligible D.L D.u D.g (fun n => (p n).eval (x.val n)) :=
    ((D.reduce_zero _).mp hz).congr (.of_forall fun n => (eval_map_apply (D.coord n) x).symm)
  obtain ⟨w,hw,he⟩ := exists_nearby_roots D.good hd hc he
  have hm : Moderate D.L D.u D.g w := by
    simpa only [sub_sub_cancel] using Moderate.sub D.good x.property hw.moderate
  let y : D.R := ⟨w,hm⟩
  refine ⟨y,((D.reduce_eq _ _).mpr hw).symm,?_⟩
  filter_upwards [he] with n hn
  rw [←eval_map_apply]
  exact hn

theorem close_root_unique (he : D.reduce x = D.reduce y) (hd : D.reduce (f.derivative.eval x) ≠ 0)
    (h : ∀ᶠ n in (D.L : Filter ℕ), D.coord n (f.eval x) = D.coord n (f.eval y)) :
    ∀ᶠ n in (D.L : Filter ℕ), D.coord n x = D.coord n y := by
  obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (p:=f) (a:=x)
  have hq' : f.derivative.eval x = q.eval x := by
    have ht := congrArg (fun p : Polynomial D.R => p.derivative.eval x) hq
    simpa only [derivative_sub,derivative_C,sub_zero,derivative_mul,derivative_X,one_mul,
      eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero] using ht
  rw [hq',reduce_eval_eq he q] at hd
  filter_upwards [h,D.coord_ne hd] with n hn hne
  have ht := congrArg (fun p : Polynomial D.R => D.coord n (p.eval y)) hq
  simp only [eval_sub,eval_C,eval_mul,eval_X,map_sub,map_mul,hn,sub_self] at ht
  exact (sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_right hne)).symm
end Data
end
end ZilberPink.Precision.RealScale
