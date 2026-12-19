import ZilberPink.DiskLiftEmbeddings
import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# Logarithmic root bound for the embeddings of a finite extension
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

namespace FieldCover

variable {k L H : Type} [Field k] [Field L] [Algebra k L]

open scoped NNReal
open Polynomial

def allowance (p : Polynomial k) (φ : k → ℂ) :=
  1 + ∑ i ∈ Finset.range p.natDegree, |Real.log ‖φ (p.coeff i)‖|

theorem allowance_nonneg (p : Polynomial k) (φ : k → ℂ) : 0 ≤ allowance p φ := by
  unfold allowance
  positivity

theorem bound_root (p : Polynomial k) (hp : p.Monic) (φ : k →+* ℂ) {z : ℂ} (hz : p.eval₂ φ z = 0) :
    Real.log ‖z‖ ≤ allowance p φ := by
  by_cases h₀ : z = 0
  · rw [h₀,norm_zero,Real.log_zero]
    exact allowance_nonneg _ _
  let m := ∑ i ∈ Finset.range p.natDegree, |Real.log ‖φ (p.coeff i)‖|
  let C : ℝ≥0 := ⟨Real.exp m,Real.exp_nonneg _⟩
  have hc : 1 ≤ C := Real.one_le_exp_iff.mpr (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  let q := p.map φ
  have hq := hp.map φ
  have hh : q.cauchyBound ≤ C + 1 := by
    rw [cauchyBound,hp.natDegree_map φ,hq.leadingCoeff,nnnorm_one,div_one]
    refine add_le_add_left (Finset.sup_le fun i hi => ?_) _
    rw [show q.coeff i = φ (p.coeff i) from coeff_map ..]
    change ‖φ (p.coeff i)‖ ≤ Real.exp m
    rcases eq_or_ne (φ (p.coeff i)) 0 with h|h
    · rw [h,norm_zero]; exact Real.exp_nonneg _
    exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr h)).mp ((le_abs_self _).trans
      (Finset.single_le_sum (f:=fun j => |Real.log ‖φ (p.coeff j)‖|) (fun _ _ => abs_nonneg _) hi))
  have hr : q.IsRoot z := by rwa [eval₂_eq_eval_map] at hz
  have hb : ‖z‖ ≤ Real.exp m + 1 := (hr.norm_lt_cauchyBound hq.ne_zero).le.trans hh
  apply (Real.log_le_iff_le_exp (norm_pos_iff.mpr h₀)).mpr
  change ‖z‖ ≤ Real.exp (1+m)
  rw [Real.exp_add]
  exact hb.trans (by nlinarith only [show (1:ℝ) ≤ Real.exp m from hc,Real.add_one_le_exp 1])

theorem Above.bound {φ : k →+* ℂ} (A : Above L φ) {x : L} (hx : IsIntegral k x) (i : Fin (Module.finrank k L)) :
    Real.log ‖A.map i x‖ ≤ allowance (minpoly k x) φ := by
  refine bound_root _ (minpoly.monic hx) φ ?_
  have h := congrArg (A.map i) (minpoly.aeval k x)
  rw [aeval_def,eval₂_eq_sum_range,map_sum,map_zero] at h
  rw [eval₂_eq_sum_range]
  simpa only [map_mul,map_pow,A.extends_map] using h

end FieldCover
end
end ZilberPink.Precision.DiskMoments
