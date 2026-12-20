import ZilberPink.PlaneBundleDegrees
import ZilberPink.LogDegreeInfinity
import ZilberPink.ACHWeight
import ZilberPink.EAInverse

/-!
# Maps between split frames and uniqueness of their splitting degrees
-/

namespace ZilberPink.Coordinates.PlaneBundle

open Matrix Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r s : ℕ} {a : Fin r → ℤ} {b : Fin s → ℤ}

theorem scaled_entry {M : Matrix (Fin s) (Fin r) ℂ} {T : Mat s} {U : Mat r}
    {C : Matrix (Fin s) (Fin r) ℂ} {z : ℂ} (hz : z ≠ 0) (hn : T.det ≠ 0)
    (he : T * diagonal (fun i => z^(b i)) * M = C * (U * diagonal (fun j => z^(a j))))
    (i : Fin s) (j : Fin r) : M i j = z^(a j - b i) * (T⁻¹ * C * U) i j := by
  have hh := congrArg (fun K : Matrix (Fin s) (Fin r) ℂ => T⁻¹ * K) he
  dsimp only at hh
  rw [Matrix.mul_assoc T,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hn),
    ← Matrix.mul_assoc T⁻¹,← Matrix.mul_assoc] at hh
  have ht := congrArg (fun K : Matrix (Fin s) (Fin r) ℂ => K i j) hh
  dsimp only at ht
  rw [diagonal_mul,mul_diagonal] at ht
  rw [zpow_sub₀ hz,div_mul_eq_mul_div]
  exact (eq_div_iff (zpow_ne_zero _ hz)).mpr (by rw [mul_comm,ht,mul_comm])

namespace Atlas.Splitting

variable {A : Atlas r} (D E : A.Splitting)

def change (z : ℂ) : Mat r := (E.frame.F z)⁻¹ * D.frame.F z

theorem change_basis (z : ℂ) : (D.change E z).det ≠ 0 := by
  rw [change,det_mul,det_nonsing_inv,Ring.inverse_eq_inv]
  exact mul_ne_zero (inv_ne_zero (E.frame.basis _)) (D.frame.basis _)

theorem change_analytic (z : ℂ) : AnalyticAt ℂ (D.change E) z := by
  obtain ⟨i,hi⟩ := A.covers z
  have hn := (A.localDet_ne_iff _ hi).mpr (E.frame.basis z)
  apply (HodgeMinors.analytic_matrix_mul ((analytic_inv_frame_at hn).comp_of_eq (E.frame.analytic i z hi) rfl)
    (D.frame.analytic i z hi)).congr
  filter_upwards [(A.opened i).eventually_mem hi] with t ht
  change ((A.B i t)⁻¹ * E.frame.F t)⁻¹ * ((A.B i t)⁻¹ * D.frame.F t) = _
  have h := isUnit_iff_ne_zero.mpr (A.basis i t ht)
  rw [Matrix.mul_inv_rev,nonsing_inv_nonsing_inv _ h,mul_assoc,mul_nonsing_inv_cancel_left _ _ h]
  rfl

theorem scaled : ∀ᶠ z : ℂ in 𝓝[≠] 0,
    (A.B A.last z⁻¹)⁻¹ * D.frame.F z⁻¹ = D.K z * diagonal (fun j => z^(D.degree j)) := by
  filter_upwards [D.regular.2] with z hz
  ext i j
  rw [mul_diagonal,hz,mul_comm]

theorem change_polynomial (i j) : ∃ p : Polynomial ℂ,
    (fun t => D.change E t i j) = p.eval ∧ (p ≠ 0 → (p.natDegree:ℤ) ≤ E.degree i - D.degree j) := by
  have ha := HodgeMinors.analytic_matrix_mul ((analytic_inv_frame_at E.invertible).comp E.regular.1) D.regular.1
  have hh : LogDegree.Leading (fun t => D.change E t i j) (D.degree j - E.degree i)
      (fun t => ((E.K t)⁻¹ * D.K t) i j) := by
    filter_upwards [D.scaled,E.scaled,self_mem_nhdsWithin,
      ((analytic_det E.regular.1).continuousAt.eventually_ne E.invertible).filter_mono nhdsWithin_le_nhds]
      with t hd he ht hk
    have hu : E.K t * diagonal (fun k => t^(E.degree k)) * D.change E t⁻¹ =
        (1 : Mat r) * (D.K t * diagonal (fun k => t^(D.degree k))) := by
      rw [← hd,← he,one_mul,change,mul_assoc,
        mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (E.frame.basis t⁻¹))]
    simpa only [mul_one] using scaled_entry ht hk hu i j
  simpa only [neg_sub] using hh.polynomial (fun z => analyticAt_pi_iff.mp
    (analyticAt_pi_iff.mp (D.change_analytic E z) i) j) (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha i) j)

private theorem matching : ∃ σ : Equiv.Perm (Fin r), ∀ i, D.degree i ≤ E.degree (σ i) := by
  have hn := D.change_basis E 0
  rw [Matrix.det_apply'] at hn
  obtain ⟨σ,_,hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  refine ⟨σ,fun i => ?_⟩
  obtain ⟨p,hp,hd⟩ := D.change_polynomial E (σ i) i
  have he := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) i (Finset.mem_univ i)
  have hh := hd (fun h => he ((congrFun hp 0).trans (by simp [h])))
  omega

theorem degree_unique : ∃ σ : Equiv.Perm (Fin r), ∀ i, D.degree i = E.degree (σ i) := by
  obtain ⟨σ,hσ⟩ := matching D E
  obtain ⟨τ,hτ⟩ := matching E D
  refine ⟨σ,fun i => le_antisymm (hσ i) (le_of_not_gt fun hi => ?_)⟩
  have hh := Finset.sum_lt_sum (fun j _ => hσ j) ⟨i,Finset.mem_univ i,hi⟩
  have hv := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hτ j)
  rw [Equiv.sum_comp] at hh hv
  exact hh.not_ge hv

end Atlas.Splitting
end
end ZilberPink.Coordinates.PlaneBundle
