import ZilberPink.MotionCuspDisk
import ZilberPink.MotionCuspMajorant

/-!
# Cusp area and scaled cutoffs on a punctured plane

The area grows at most linearly in the number of ends
and logarithmically in the ratio of scales. Multiplying
the density by a constant scales the area quadratically
and the cutoff variation linearly.
-/

namespace ZilberPink.Energy

open MeasureTheory Set

theorem PlanarCutoff.scale {U B : Set ℂ} {ψ ρ : ℂ → ℝ} {P T C V K : ℝ}
    (h : PlanarCutoff U B ψ ρ P T C V) (hK : 0 < K) :
    PlanarCutoff U B ψ (fun z => K * ρ z) P T (K*C) (K^2*V) := by
  refine ⟨h.compact,h.sub,h.regular,h.bounded,h.support,measurable_const.mul h.measurable,
    continuousOn_const.mul h.continuous,fun _ hz => mul_pos hK (h.pos _ hz),?_,?_⟩
  · simp_rw [mul_pow]
    rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left h.area (sq_nonneg K)
  · change (∫ z in B, K * ρ z * ‖fderiv ℝ ψ z‖) ≤ _
    simp_rw [mul_assoc]
    rw [integral_const_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h.variation hK.le

namespace Cutoff.CuspScale

variable {P : Finset ℂ} (B : CuspScale P)

theorem nonempty_of_nonempty (hn : P.Nonempty) : Nonempty (CuspScale P) := by
  classical
  let v := fun t : ℂ × ℂ => if t.1 = t.2 then (1:ℝ) else dist t.1 t.2
  obtain ⟨m,_,hm⟩ := (P ×ˢ P).exists_min_image v (hn.product hn)
  obtain ⟨x,_,hx⟩ := P.exists_max_image norm hn
  have hv : 0 < v m := by
    unfold v
    split
    · norm_num
    · exact dist_pos.mpr ‹_›
  refine ⟨⟨v m / 3,2 * ‖x‖ + v m,hn,by positivity,by linarith [norm_nonneg x],?_,?_⟩⟩
  · intro p hp q hq hne
    have he := hm (p,q) (Finset.mem_product.mpr ⟨hp,hq⟩)
    rw [show v (p,q) = dist p q by simp [v,hne]] at he
    linarith
  · intro p hp
    linarith [hx p hp]

private theorem radial_area :
    (∫ z, logRadial B.window z) ≤ 400 * (1 + Real.log (B.R/B.ε)) := by
  have h₀ := Real.log_nonneg ((one_le_div B.ε_pos).mpr B.le_radius)
  have hlog := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have hm := B.window_integral
  have hi : (∫ v, B.window v) ≤ 41 + Real.log (B.R/B.ε) := by
    rw [hm.2,Real.log_mul (by norm_num) B.R_pos.ne',Real.log_div B.R_pos.ne' B.ε_pos.ne']
    linarith [Real.pi_lt_four]
  rw [(logRadial_integral hm.1).2]
  calc
    _ ≤ 8 * (41 + Real.log (B.R/B.ε)) :=
      mul_le_mul (by linarith [Real.pi_lt_four]) hi (integral_nonneg B.window_nonneg) (by norm_num)
    _ ≤ _ := by linarith

theorem area : Integrable (fun z => B.density z ^ 2) ∧
    (∫ z, B.density z ^ 2) ≤ (400 * (1 + Real.log (B.R/B.ε))) * (P.card + 1) := by
  let q := logRadial B.window
  have hq : Integrable q := (logRadial_integral B.window_integral.1).1
  have hi (p : ℂ) : Integrable (fun x => q (x-p)) := hq.comp_sub_right p
  have hs := integrable_finsetSum P (fun p _ => hi p)
  have hm : Integrable (fun x => q x + ∑ p ∈ P, q (x-p)) := hq.add hs
  have hd : Integrable (fun x => B.density x ^ 2) :=
    hm.mono' (B.measurable_density.pow_const 2).aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact B.density_sq_le z)
  refine ⟨hd,(integral_mono hd hm B.density_sq_le).trans ?_⟩
  rw [integral_add hq hs,integral_finsetSum P (fun p _ => hi p)]
  simp_rw [integral_sub_right_eq_self q]
  rw [Finset.sum_const,nsmul_eq_mul]
  calc
    _ = (∫ x, q x) * (P.card + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right B.radial_area (by positivity)

theorem exists_planarCutoff {T K : ℝ} (hT : 0 < T) (hK : 0 < K) :
    ∃ ψ, PlanarCutoff (P : Set ℂ)ᶜ (depthRegion P B.ε B.R (2*T)) ψ
      (fun z => K * B.density z) (P.card+1) T (K * (2 * Real.pi))
      (K^2 * (400 * (1 + Real.log (B.R/B.ε)))) ∧
      ∀ z ∈ depthRegion P B.ε B.R T, ψ z = 1 := by
  obtain ⟨hi,ha⟩ := B.area
  obtain ⟨ψ,hψ,he⟩ := Cutoff.exists_planarCutoff B.ε_pos B.R_pos hT B.measurable_density B.density_nonneg
    B.continuousOn_density (fun _ hx => B.density_pos hx)
    (fun _ hp _ h₀ hx => B.inner_bound hp h₀ hx) (fun _ hx => B.outer_bound hx)
    ((setIntegral_le_integral hi (.of_forall fun _ => sq_nonneg _)).trans ha)
  exact ⟨ψ,hψ.scale hK,he⟩

end Cutoff.CuspScale
end ZilberPink.Energy
