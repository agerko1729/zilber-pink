import ZilberPink.MotionCusp
import ZilberPink.MotionCuspAnnulus

/-!
# A cusp density with uniform area

Use the nearest puncture and a second puncture
minimizing the gap in logarithmic radii. The density
squared is bounded by the sum over ordered pairs of
translates of radial profiles with fixed integral.
-/

namespace ZilberPink.Energy.Cutoff.CuspScale

open Set Metric MeasureTheory

noncomputable section

variable {P : Finset ℂ} (B : CuspScale P)

private def pairTail (t : ℂ × ℂ) (x : ℂ) :=
  logRadial (logTail (Real.log (dist t.2 t.1))) (x - t.1)

private theorem pairTail_nonneg (t : ℂ × ℂ) (x : ℂ) : 0 ≤ pairTail t x :=
  div_nonneg (logTail_nonneg _ _) (sq_nonneg _)

private theorem pairTail_integral (t : ℂ × ℂ) :
    Integrable (pairTail t) ∧ (∫ x, pairTail t x) ≤ 160 := by
  obtain ⟨hi,he⟩ := logTail_integral (Real.log (dist t.2 t.1))
  obtain ⟨hj,hf⟩ := logRadial_integral hi
  refine ⟨hj.comp_sub_right _,?_⟩
  unfold pairTail
  rw [integral_sub_right_eq_self,hf,he]
  nlinarith [Real.pi_pos,Real.pi_lt_four]

private theorem uniformDensity_sq_le (x : ℂ) :
    B.uniformDensity x ^ 2 ≤ ∑ t ∈ P ×ˢ P, pairTail t x := by
  by_cases hx : x ∈ P
  · rw [B.uniformDensity_zero hx,zero_pow (by norm_num)]
    exact Finset.sum_nonneg fun t _ => pairTail_nonneg _ _
  obtain ⟨p,hp,hd⟩ := P.finite_toSet.isCompact.exists_infDist_eq_dist B.nonempty x
  obtain ⟨q,hq,hg⟩ := Finset.exists_mem_eq_inf' B.nonempty (fun q => annulusGap p q x)
  have ht : pairTail (p,q) x ≤ ∑ t ∈ P ×ˢ P, pairTail t x :=
    Finset.single_le_sum (fun s _ => pairTail_nonneg s x) (Finset.mem_product.mpr ⟨hp,hq⟩)
  refine le_trans ?_ ht
  have hr : 0 < dist x p := hd ▸ B.distance_pos hx
  have hs := B.uniformSpeed_pos hx
  have h₁ : dist x p ≤ B.uniformSpeed x :=
    hd ▸ (B.distance_le x).trans (B.speed_le_uniformSpeed x)
  have h₂ : dist x p * |Real.log (dist x p) - Real.log (dist q p)| ≤ B.uniformSpeed x :=
    hg.symm.trans_le (B.annulusSpeed_le_uniformSpeed hp x)
  have h₃ := pow_le_pow_left₀ (show 0 ≤ dist x p * |Real.log (dist x p) - Real.log (dist q p)| by positivity) h₂ 2
  rw [mul_pow,sq_abs] at h₃
  change (B.uniformSpeed x)⁻¹^2 ≤ logRadial (logTail (Real.log (dist q p))) (x-p)
  rw [inv_pow,← one_div,logRadial,← dist_eq_norm,logTail,← div_eq_mul_inv,div_div,
    div_le_div_iff₀ (sq_pos_of_pos hs) (by positivity)]
  nlinarith only [h₃,pow_le_pow_left₀ hr.le h₁ 2,sq_nonneg (B.uniformSpeed x)]

theorem uniform_area : Integrable (fun z => B.uniformDensity z ^ 2) ∧
    (∫ z, B.uniformDensity z ^ 2) ≤ 160 * (P.card : ℝ)^2 := by
  have hi (t) (_ : t ∈ P ×ˢ P) := (pairTail_integral t).1
  have hm := integrable_finsetSum (P ×ˢ P) hi
  have hd : Integrable (fun z => B.uniformDensity z ^ 2) :=
    hm.mono' (B.measurable_uniformDensity.pow_const 2).aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact B.uniformDensity_sq_le z)
  refine ⟨hd,(integral_mono hd hm B.uniformDensity_sq_le).trans ?_⟩
  rw [integral_finsetSum (P ×ˢ P) hi]
  calc
    _ ≤ ∑ _ ∈ P ×ˢ P, (160:ℝ) := Finset.sum_le_sum fun t _ => (pairTail_integral t).2
    _ = _ := by rw [Finset.sum_const,Finset.card_product,nsmul_eq_mul,Nat.cast_mul]; ring

theorem exists_uniform_cutoff {T K : ℝ} (hT : 0 < T) (hK : 0 < K) :
    ∃ ψ, PlanarCutoff (P : Set ℂ)ᶜ (depthRegion P B.ε B.R (2*T)) ψ
      (fun z => K * B.uniformDensity z) (P.card+1) T (K * (2 * Real.pi)) (K^2 * (160 * P.card)) ∧
      ∀ z ∈ depthRegion P B.ε B.R T, ψ z = 1 := by
  obtain ⟨hi,ha⟩ := B.uniform_area
  have ht : (∫ z in depthRegion P B.ε B.R (2*T), B.uniformDensity z ^ 2) ≤
      (160 * P.card) * (P.card + 1) :=
    ((setIntegral_le_integral hi (.of_forall fun _ => sq_nonneg _)).trans ha).trans
      (by nlinarith only [Nat.cast_nonneg (α := ℝ) P.card])
  obtain ⟨ψ,hψ,he⟩ := Cutoff.exists_planarCutoff B.ε_pos B.R_pos hT B.measurable_uniformDensity
    B.uniformDensity_nonneg B.continuousOn_uniformDensity (fun _ hx => B.uniformDensity_pos hx)
    (fun _ hp z h₀ hx => (B.uniformDensity_le z).trans (B.inner_bound hp h₀ hx))
    (fun z hx => (B.uniformDensity_le z).trans (B.outer_bound hx)) ht
  exact ⟨ψ,hψ.scale hK,he⟩

end
end ZilberPink.Energy.Cutoff.CuspScale
