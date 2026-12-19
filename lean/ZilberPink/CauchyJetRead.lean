import ZilberPink.CauchyJetTail
import ZilberPink.CauchyJetRows
import ZilberPink.FrameTaylorConvolution

namespace ZilberPink.CauchyJet

open Set Function Filter
open scoped Topology
noncomputable section


open Metric

open FrameTaylor
open OrbitDescent.Jet (coeff)
variable {I : Type} [Fintype I] {d : ℕ} {u : ℂ → I → ℂ}

theorem projection (f : ℂ → EuclideanSpace ℂ I) (hf : AnalyticAt ℂ f 0) (k : ℕ) (i : I) :
    coefficient f k i = coeff (fun z => f z i) k := by
  let e : EuclideanSpace ℂ I →L[ℂ] ℂ := EuclideanSpace.proj i
  have he : iteratedDeriv k (e ∘ f) 0 = e (iteratedDeriv k f 0) := by
    rw [iteratedDeriv_eq_iteratedFDeriv,iteratedDeriv_eq_iteratedFDeriv,
      e.iteratedFDeriv_comp_left (hf.contDiffAt : ContDiffAt ℂ k f 0) le_rfl]
    rfl
  change e ((k.factorial:ℂ)⁻¹ • iteratedDeriv k f 0) = iteratedDeriv k (e ∘ f) 0 / _
  rw [map_smul,smul_eq_mul,he,div_eq_inv_mul]

theorem row_read (hu : AnalyticAt ℂ (fun z => eu (u z)) 0) (k : Fin d) :
    row (read d u) k = coefficient (fun z => eu (u z)) k := by
  ext i
  exact (projection _ hu _ i).symm

omit [Fintype I] in
theorem eu_polynomial (v : Modes I d → ℂ) (t : ℂ) :
    eu (polynomial v t) = ∑ j : Fin d, t^j.val • row v j := by
  ext i
  change _ = (EuclideanSpace.proj i : EuclideanSpace ℂ I →L[ℂ] ℂ) _
  rw [map_sum]
  rfl

theorem polynomial_read (hu : AnalyticAt ℂ (fun z => eu (u z)) 0) (d : ℕ) (t : ℂ) :
    eu (polynomial (read d u) t) = partialSum (fun z => eu (u z)) d t := by
  rw [eu_polynomial]
  simp only [row_read hu,partialSum]
  exact Fin.sum_univ_eq_sum_range (fun k => t^k • coefficient (fun z => eu (u z)) k) d

theorem polynomial_bound {R : ℝ} (hR : 1 ≤ R) (v : Modes I d → ℂ) {t : ℂ} (ht : ‖t‖ ≤ R) :
    ‖eu (polynomial v t)‖ ≤ (2*R)^d * ‖eu v‖ := by
  have hd : (d:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
  rw [eu_polynomial,mul_pow,mul_assoc]
  calc
    _ ≤ ∑ j : Fin d, ‖t^j.val • row v j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d, R^d * ‖eu v‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul,norm_pow]
      exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) ht _).trans
        (pow_le_pow_right₀ hR j.isLt.le)) (row_le v j) (norm_nonneg _) (by positivity)
    _ = (d:ℝ)*(R^d*‖eu v‖) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hd (by positivity)

theorem read_bound {r M R : ℝ} (h : DiskBound (fun z => eu (u z)) r M) (hR : 1 ≤ R) (hr : r⁻¹ ≤ R)
    (d : ℕ) : ‖eu (read d u)‖ ≤ (2*R)^d * M := by
  have hm := h.nonneg
  have hp := h.pos
  rw [mul_pow,mul_assoc]
  refine norm_of_rows _ (by positivity) fun j => ?_
  rw [row_read (h.analytic _ (by simpa using hp.le))]
  refine (h.coefficient_le _).trans ?_
  rw [div_eq_inv_mul,← inv_pow]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) hr _).trans
    (pow_le_pow_right₀ hR j.isLt.le)) hm

end
end ZilberPink.CauchyJet
