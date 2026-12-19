import ZilberPink.QCPolynomial
import Mathlib.Analysis.Analytic.Basic

/-!
# Uniqueness of analytic germs on the curve

The common factor separates successive Taylor degrees.
Within each degree the rates distinguish the monomials.
-/

namespace ZilberPink.Separation.Curve

open Filter MvPolynomial
open scoped Topology

variable {d k : ℕ}

private theorem polynomial_diagonal (g : MultilinearMap ℂ (fun _ : Fin k => Point d) ℂ) :
    ∃ p : MvPolynomial (Fin d) ℂ, ∀ x, eval x p = g (fun _ => x) := by
  classical
  let b : Fin d → Point d := fun i => Pi.single i 1
  refine ⟨∑ j : Fin k → Fin d, (∏ i, X (j i)) * C (g (fun i => b (j i))),fun x => ?_⟩
  have hx : (∑ i, x i • b i) = x := by ext i; simp [b,Finset.sum_apply,Pi.single_apply]
  have ht := g.map_sum (fun (_ : Fin k) i => x i • b i)
  simp only [hx] at ht
  rw [ht,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [g.map_smul_univ]
  simp only [map_mul,map_prod,eval_X,eval_C,smul_eq_mul]

private theorem diagonal_path (g : MultilinearMap ℂ (fun _ : Fin k => Point d) ℂ) (t : ℝ) :
    ‖g (fun _ => path d t)‖ = (decay d t)^k * ‖g (fun _ => factors d t)‖ := by
  rw [path_real,g.map_smul_univ,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < decay d t from Real.exp_pos _)]

theorem unique_path {f : Point d → ℂ} (hf : AnalyticAt ℂ f 0)
    (hz : ∀ᶠ t : ℝ in atTop, f (path d t) = 0) :
    ∀ᶠ x in 𝓝 0, f x = 0 := by
  obtain ⟨p,hp⟩ := hf
  have hall (k : ℕ) : ∀ y, p.partialSum k y = 0 := by
    induction k with
    | zero => simp [FormalMultilinearSeries.partialSum]
    | succ k ih =>
      let g := (p k).toMultilinearMap
      have he (y) : p.partialSum (k+1) y = g (fun _ => y) := by
        rw [FormalMultilinearSeries.partialSum,Finset.sum_range_succ]
        change p.partialSum k y + g (fun _ => y) = _
        rw [ih,zero_add]
      obtain ⟨q,hq⟩ := polynomial_diagonal g
      obtain ⟨C,hC,hbound⟩ := (hp.isBigO_sub_partialSum_pow (k+1)).exists_pos
      have hq' : q = 0 := by
        apply polynomial_eq_zero q (C := C)
        filter_upwards [hz,(path_tendsto d).eventually hbound.bound,eventually_ge_atTop 0] with t ht hl ht'
        simp only [zero_add,ht,he,zero_sub,norm_neg,Real.norm_eq_abs,abs_pow,abs_norm] at hl
        rw [diagonal_path,← hq] at hl
        have hR := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (path_bound d ht') (k+1)) hC.le
        have hle := hl.trans hR
        rw [pow_succ,mul_left_comm C] at hle
        exact le_of_mul_le_mul_left hle (pow_pos (Real.exp_pos _) _)
      intro y
      rw [he,← hq,hq',map_zero]
  filter_upwards [hp.tendsto_partialSum] with y hy
  simp only [hall,zero_add] at hy
  exact tendsto_nhds_unique hy tendsto_const_nhds

end ZilberPink.Separation.Curve
