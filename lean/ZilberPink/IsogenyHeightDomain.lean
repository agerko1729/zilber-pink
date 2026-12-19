import ZilberPink.CMFundamentalBound
import ZilberPink.IsogenyHeightWeil
import ZilberPink.IsogenyHeightCost

/-!
# Bounding the Weil form in a reduced elliptic marking

The exponential pole at the cusp bounds the imaginary part
by a constant plus the logarithmic size of the j-value.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open UpperCharts UpperHalfPlane ModularGroup MatrixGroups Delta Filter
open scoped Topology

theorem log_lower : ∃ A : ℝ, 1 ≤ A ∧ ∀ z : ℍ, z.im ≤ A + Real.log (max 1 ‖J z + 768‖) := by
  obtain ⟨C,hC,h⟩ := estimate_cusp 768
  have hu : Tendsto (fun z : ℍ => (z : ℂ)) atImInfty cusp := tendsto_comap_iff.mpr tendsto_comap
  obtain ⟨Y,hY⟩ := (atImInfty_mem _).mp (hu.eventually h)
  let A := max 1 (max Y (Real.log (1+C)))
  refine ⟨A,le_max_left ..,fun z => ?_⟩
  let r := max 1 ‖J z + 768‖
  have hr : 1 ≤ r := le_max_left ..
  rcases le_total z.im Y with hh | hh
  · exact (hh.trans ((le_max_left ..).trans (le_max_right ..))).trans (le_add_of_nonneg_right (Real.log_nonneg hr))
  have he : |‖J z + 768‖ - Real.exp (2*Real.pi*z.im)| ≤ C := hY z hh
  have ht : Real.exp (2*Real.pi*z.im) ≤ (1+C)*r := by
    have h' : ‖J z + 768‖ ≤ r := le_max_right ..
    linarith only [(abs_le.mp he).1,h',le_mul_of_one_le_right hC hr]
  have hk := Real.log_le_log (Real.exp_pos _) ht
  rw [Real.log_exp,Real.log_mul (by positivity) (by positivity)] at hk
  exact ((le_mul_of_one_le_left z.im_pos.le (by linarith [Real.two_le_pi])).trans hk).trans
    (add_le_add_left ((le_max_right ..).trans (le_max_right ..)) _)

private theorem diagonal_bound {t : ℍ} (ht : t ∈ fd) (i : Fin 2) :
    (weilForm 1 label form (splitting t) i i).re ≤ 2+t.im := by
  have hy := three_le_four_mul_im_sq_of_mem_fd ht
  have hx := abs_le.mp ht.2
  have hp : (1:ℝ)/2 ≤ t.im := by nlinarith only [hy,t.im_pos]
  apply le_of_mul_le_mul_left _ t.im_pos
  rw [show t.im * _ = _ from weil_diagonal t.im_pos i]
  split_ifs
  · nlinarith only [hp]
  change t.re*t.re + t.im*t.im ≤ _
  nlinarith only [hx.1,hx.2,hp]

theorem Cost.log_bound {x : ℂ} {b : ℕ} (h : Cost x b) :
    Real.log (max 1 ‖jInvariant x‖) ≤ 32*(b:ℝ)^2 := by
  obtain ⟨E,hE,_,hm,hd,hh⟩ := h
  letI := hE
  let t : E := ⟨x,hm 0⟩
  have ht := parameterCost_le hd (hh E le_rfl (fun _ => t) rfl 0)
  have he := log_norm_jInvariant (algebraMap E ℂ) t
  change Real.log (max 1 ‖jInvariant x‖) ≤ 16*parameterCost t at he
  linarith only [ht,he]

theorem exists_reduced_marking :
    ∃ N : ℕ, ∀ {b : ℕ}, 2 ≤ b → ∀ {x : ℂ}, x ∉ twice → Cost x b →
      ∃ g : SL(2,ℤ), ∀ i, (weilForm 1 label form (splitting (frac g ((Patch.pick x).value x))) i i).re ≤ (b:ℝ)^N := by
  obtain ⟨A,hA,h⟩ := log_lower
  obtain ⟨N,hN⟩ := exists_nat_gt (A+34)
  refine ⟨N+2,fun {b} hb {x} hx hc => ?_⟩
  have hp := PlaneGraph.mem_pick hx
  let z : ℍ := ⟨(Patch.pick x).value x,(Patch.pick x).positive_value hp⟩
  obtain ⟨g,hg⟩ := exists_smul_mem_fd z
  let t := g • z
  have he : J t + 768 = jInvariant x := by rw [modular_J.action g z]; exact J_patch _ hp
  have hy := h t
  rw [he] at hy
  have hB : 1 ≤ (b:ℝ)^2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
  have hC : A+34 ≤ (b:ℝ)^N := hN.le.trans (by
    exact_mod_cast Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb N))
  refine ⟨g,fun i => ?_⟩
  rw [show frac g ((Patch.pick x).value x) = (t:ℂ) from frac_smul g z,pow_add]
  refine (diagonal_bound hg i).trans ((show 2+t.im ≤ (A+34)*(b:ℝ)^2 from ?_).trans
    (mul_le_mul_of_nonneg_right hC (by positivity)))
  linarith only [hy,hc.log_bound,le_mul_of_one_le_right (show 0 ≤ A+2 by linarith) hB]

end
end ZilberPink.Legendre.IsogenyHeight
