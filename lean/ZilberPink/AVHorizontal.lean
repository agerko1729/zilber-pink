import ZilberPink.AVPolarization
import ZilberPink.FlagMatch
import ZilberPink.PeriodFrame

/-!
# Horizontal frames on a Hodge summand

Write the substructure's splitting columns at the center in an
adapted holomorphic frame of the ambient variation. Move these
linear combinations in that frame and project by the flat adjoint.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {d r s : ℕ} {a : Fin r → ℤ} {b : Fin s → ℤ} {B H : Vec d → Mat r}
    {C : Vec d → Mat s}

private theorem step_eq_of_columns {B C : Mat r} (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (h : ∀ j, C.col j ∈ step a B (a j)) : ∀ p, step a C p = step a B p := by
  have he : flagMatch a B C = 0 := by
    funext ⟨i,j⟩
    change (if a i < a j then (B.adjugate * C) i j else 0) = 0
    by_cases hl : a i < a j
    · rw [if_pos hl]
      have hz := (mem_step_iff a B (isUnit_iff_ne_zero.mpr hB) _ _).mp (h j) i hl.not_ge
      change (B⁻¹ * C) i j = 0 at hz
      rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hB)
    · exact if_neg hl
  exact fun p => ((flagMatch_eq_zero a hB hC).mp he p).symm

private theorem analytic_compression (hb : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0)
    (P : Matrix (Fin s) (Fin r) ℂ) (S : Matrix (Fin r) (Fin s) ℂ) (i j : Fin s) :
    AnalyticAt ℂ (fun t => (P * B t * S) i j) 0 := by
  simp only [Matrix.mul_apply]
  apply Finset.analyticAt_fun_sum
  intro k _
  apply AnalyticAt.mul _ analyticAt_const
  exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.fun_mul (hb l k)

private theorem tangent_compression (hb : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0)
    (P : Matrix (Fin s) (Fin r) ℂ) (S : Matrix (Fin r) (Fin s) ℂ) (v : Vec d) :
    tangent (fun t => P * B t * S) v = P * tangent B v * S := by
  ext i j
  have ha (k) : AnalyticAt ℂ (fun t => (P * B t) i k) 0 := by
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.fun_mul (hb l k)
  change fderiv ℂ (fun t => ∑ k, (P * B t) i k * S k j) 0 v = ∑ k, (P * tangent B v) i k * S k j
  rw [fderiv_fun_sum (fun k _ => (ha k).differentiableAt.mul_const _), ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [fderiv_mul_const (ha k).differentiableAt, ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm]
  congr 1
  simp only [Matrix.mul_apply, tangent]
  rw [fderiv_fun_sum (fun l _ => (hb l k).differentiableAt.const_mul _), ContinuousLinearMap.sum_apply]
  exact Finset.sum_congr rfl fun l _ => by rw [fderiv_const_mul (hb l k).differentiableAt]; rfl

theorem HorizontalFrame.exists_of_summand (hb : HorizontalFrame a H B)
    (P : Matrix (Fin s) (Fin r) ℂ) (A : Matrix (Fin r) (Fin s) ℂ) (he : P * A = 1)
    (ha : ∀ p, Set.MapsTo A.mulVec (step b (C 0) p) (step a (H 0) p))
    (hp : ∀ᶠ t in 𝓝 0, (C t).det ≠ 0 ∧ ∀ p, Set.MapsTo P.mulVec (step a (H t) p) (step b (C t) p)) :
    ∃ D, HorizontalFrame b C D := by
  have hu := isUnit_iff_ne_zero.mpr hb.flags.self_of_nhds.1
  let S := (B 0)⁻¹ * (A * C 0)
  have hs (i j) (h : a i < b j) : S i j = 0 := by
    have hv := ha (b j) (column_mem_step b (C 0) j)
    rw [← hb.flags.self_of_nhds.2] at hv
    exact (mem_step_iff a _ hu _ _).mp hv i h.not_ge
  let D := fun t => P * B t * S
  have hd : D 0 = C 0 := by
    simp only [D, S, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc P (B 0), (B 0).mul_nonsing_inv hu, Matrix.mul_one, he, Matrix.one_mul]
  have hD : ∀ i j, AnalyticAt ℂ (fun t => D t i j) 0 := analytic_compression hb.analytic P S
  have hn : (D 0).det ≠ 0 := by rw [hd]; exact hp.self_of_nhds.1
  refine ⟨D, hD, ?_, fun v j => ?_⟩
  · filter_upwards [hb.flags, hp, (analytic_det_frame hD).continuousAt.eventually_ne hn] with t ht hc hdt
    refine ⟨hdt, step_eq_of_columns hc.1 hdt fun j => ?_⟩
    change (P * B t * S).col j ∈ _
    rw [Matrix.mul_assoc]
    apply hc.2 (b j)
    rw [← ht.2]
    exact ⟨S.col j, fun i hi => hs i j (lt_of_not_ge hi), rfl⟩
  · rw [hd, show tangent D v = _ from tangent_compression hb.analytic P S v, Matrix.mul_assoc]
    apply hp.self_of_nhds.2 (b j - 1)
    rw [← hb.flags.self_of_nhds.2]
    apply (mem_step_iff a _ hu _ _).mpr
    intro i hi
    change ((B 0)⁻¹ * (tangent B v * S)) i j = 0
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : a k < b j
    · rw [hs k j hk, mul_zero]
    · have hz : ((B 0)⁻¹ * tangent B v) i k = 0 :=
        (mem_step_iff a _ hu _ _).mp (hb.horizontal v k) i (by omega)
      rw [hz, zero_mul]

end ZilberPink.Coordinates
