import ZilberPink.CMSeparate
import ZilberPink.CMSeparateRatio
import ZilberPink.LegendreModularOrbits

/-!
# Separation from a fixed singular modulus

The sextic denominator of the reciprocal difference has only
exceptional parameters as roots. The bound counts repeated roots.
-/

namespace ZilberPink.Legendre

open Polynomial
noncomputable section

variable {c : ℂ}

theorem inverse_parameter_bound (hc : c ∈ exceptional) :
    ∃ A : ℝ, 0 < A ∧ ∀ {m : ℕ} {x : ℂ}, x ∈ parameterPoints m → ‖(x-c)⁻¹‖ ≤ A * (m:ℝ) := by
  obtain ⟨C,hC,hs⟩ := parameter_separation hc
  refine ⟨C⁻¹,inv_pos.mpr hC,fun {m x} hx => ?_⟩
  by_cases he : x = c
  · rw [he,sub_self,inv_zero,norm_zero]; positivity
  rw [norm_inv,le_inv_mul_iff₀ hC,← div_eq_mul_inv,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr he))]
  exact hs m x hx he

private theorem exceptional_same_j {x : ℂ} (h₀ : x ≠ 0) (h₁ : x ≠ 1) (hc : c ∈ exceptional)
    (h : jInvariant x = jInvariant c) : x ∈ exceptional := by
  obtain ⟨z,hz,hq,he⟩ := (exceptional_iff_singular_modulus hc.1 hc.2.1).mp hc
  exact (exceptional_iff_singular_modulus h₀ h₁).mpr ⟨z,hz,hq,h.trans he⟩

theorem inverse_j_bound (hc : c ∈ exceptional) :
    ∃ A : ℝ, 0 < A ∧ ∀ {m : ℕ} {x : ℂ}, x ∈ parameterPoints m →
      ‖(jInvariant x - jInvariant c)⁻¹‖ ≤ A * (m:ℝ)^6 := by
  let p : Polynomial ℂ := X^2*(1-X)^2
  let q : Polynomial ℂ := C 256 * (1-X+X^2)^3 - p * C (jInvariant c)
  have hd : q.natDegree = 6 := by unfold q p; compute_degree!
  have hp : p.natDegree ≤ q.natDegree := by rw [hd]; unfold p; compute_degree!
  have he {x : ℂ} (h₀ : x ≠ 0) (h₁ : x ≠ 1) :
      jInvariant x - jInvariant c = q.eval x / p.eval x := by
    rw [jInvariant,div_sub' (mul_ne_zero (pow_ne_zero 2 h₀) (pow_ne_zero 2 (sub_ne_zero.mpr h₁.symm)))]
    simp [q,p]
  have hh {v : ℂ} (hv : v ∈ q.roots) : v ∈ exceptional := by
    have hv' : q.eval v = 0 := isRoot_of_mem_roots hv
    have h₀ : v ≠ 0 := by rintro rfl; norm_num [q,p] at hv'
    have h₁ : v ≠ 1 := by rintro rfl; norm_num [q,p] at hv'
    exact exceptional_same_j h₀ h₁ hc (sub_eq_zero.mp (by rw [he h₀ h₁,hv',zero_div]))
  obtain ⟨A,hA,h⟩ := CM.ratio_bound (S := parameterPoints) (t := id) (k := 1) p q hp
    (fun hx => parameterPoints_pos hx) (fun v hv => by simpa only [id_eq,pow_one] using inverse_parameter_bound (hh hv))
  refine ⟨A,hA,fun {m x} hx => ?_⟩
  rw [he hx.1.1 hx.1.2.1,inv_div]
  simpa only [id_eq,hd,one_mul] using h hx

end
end ZilberPink.Legendre
