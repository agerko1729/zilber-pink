import ZilberPink.FlagDegreeGrowth
import ZilberPink.FlagDegreeMetric

/-!
# Polarized estimates on a rescaled logarithmic disk
-/

namespace ZilberPink.Coordinates.FlagDegree

open Filter Matrix HodgeMinors Plucker PuncturedLine Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r k : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H U : ℂ → Mat r} {b : ℝ} {e : Rows r k} {u : ℂ} {n : ℕ}

theorem diagonal_bound (hb : 0 < b) (h : ∀ z ∈ upper, HorizontalAt w a Q H z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ i, ‖t‖ * (weilForm w a Q (diskFrame H b 1 t) i i).re ≤ C := by
  obtain ⟨C,l,hC⟩ := halfplane_diagonal h
  let D := 2 + |((1:ℕ):ℝ)/b| * ‖turn‖
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨C * (2*D)^l,by positivity,?_⟩
  have hL := logCoord_growth (l := 𝓝[≠] (0:ℂ)) (t := id) nhdsWithin_le_nhds self_mem_nhdsWithin
  filter_upwards [eventually_disk,hL.large.eventually (eventually_ge_atTop 1),log_small l] with t ht hl hs i
  let z := logParameter b 1 (Complex.log t)
  have hz : 1 ≤ z.im := logParameter_height hb 1 (by rw [Complex.exp_log ht.1]; exact ht.2.le)
  change 1 ≤ ‖logCoord t‖ at hl
  have hh : 1 + ‖z‖ ≤ (2 * D) * ‖logCoord t‖ := calc
    _ ≤ D * (1 + ‖logCoord t‖) := logParameter_norm b 1 t
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hl hD]
  calc
    _ ≤ ‖t‖ * (C * (1 + ‖z‖)^l) := mul_le_mul_of_nonneg_left (hC z hz i) (norm_nonneg _)
    _ ≤ ‖t‖ * (C * ((2*D)*‖logCoord t‖)^l) := by gcongr
    _ = (C * (2*D)^l) * (‖t‖ * ‖logCoord t‖^l) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hs

theorem test_order (hb : 0 < b) (h : ∀ z ∈ upper, HorizontalAt w a Q H z) (he : Select a p e)
    (hu : u ≠ 0) (hn : Mild U (n+1)) (s : Rows r k) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝[≠] (0:ℂ),
      ‖t‖^((n+1)*(3*k)) * HodgeMinors.test w a Q (fun z => diskFrame H b 1 (z/u)) U e s s 0 t ≤ C := by
  have hm : Mild (fun t => U t * (formMatrix Q)⁻¹) (n+1) :=
    hn.mul (Mild.of_continuous (continuousAt_const (y := (formMatrix Q)⁻¹)))
  obtain ⟨C,hC,hb'⟩ := hm
  obtain ⟨D,hD,hv⟩ := diagonal_bound hb h
  let A := max C (‖u‖*D)
  have hA : 0 ≤ A := hC.trans (le_max_left _ _)
  refine ⟨(Fintype.card (Rows r k):ℝ)^2 * A^(3*k),?_⟩
  filter_upwards [eventually_disk,hb',(tendsto_div_puncture hu).eventually (eventually_disk.and hv)]
    with t ht hU hv
  let K := fun t => diskFrame H b 1 (t/u)
  have hK : Polarized w a Q (K t) :=
    (h _ (logParameter_mem hb 1 (by rw [Complex.exp_log hv.1.1]; exact hv.1.2.le))).1
  have hp : 0 < ‖t‖^(n+1) := pow_pos (norm_pos_iff.mpr ht.1) _
  have hi (i) : (weilForm w a Q (K t) i i).re ≤ A / ‖t‖^(n+1) := by
    apply (le_div_iff₀ hp).mpr
    have hd := mul_le_mul_of_nonneg_left (hv.2 i) (norm_nonneg u)
    rw [← mul_assoc,← norm_mul,mul_div_cancel₀ _ hu] at hd
    rw [mul_comm,pow_succ,mul_assoc]
    exact ((mul_le_mul_of_nonneg_left hd (by positivity)).trans (mul_le_of_le_one_left
      (by positivity) (pow_le_one₀ (norm_nonneg _) ht.2.le))).trans (le_max_right _ _)
  have hj (i j) : ‖(U t * (formMatrix Q)⁻¹) i j‖ ≤ A / ‖t‖^(n+1) :=
    (le_div_iff₀' hp).mpr ((hU i j).trans (le_max_left _ _))
  have hh := test_bound he hK (div_nonneg hA hp.le) hi hj s s 0
  rw [norm_zero,add_zero,mul_one,div_pow,← mul_div_assoc,← pow_mul] at hh
  exact (le_div_iff₀' (pow_pos (norm_pos_iff.mpr ht.1) _)).mp hh

end
end ZilberPink.Coordinates.FlagDegree
