import ZilberPink.MotionCuspGaps
import ZilberPink.YXConclusion

/-!
# Aligning cusp neighborhoods with the generator paths

At depth zero the cusp truncation already contains
the disks used along the generator paths. Positive
depths enlarge this region.
-/

namespace ZilberPink.Energy.Cut

open Set Hermitian Cutoff Metric

variable {P : Finset ℂ} {R ε : ℝ} {A : Axis} {z : ℂ}

noncomputable def Bounds.cuspScale (h : Bounds P z R ε A) : CuspScale P where
  ε := ε / 2
  R := 4 * R
  nonempty := h.nonempty
  ε_pos := half_pos h.pos
  le_radius := by
    obtain ⟨p,hp⟩ := h.nonempty
    linarith [h.size p hp,norm_nonneg p,h.radius_pos]
  sep := fun p hp q hq hpq => by linarith [h.gaps p hp q hq hpq,A.dx p q,h.pos]
  bound := fun p hp => by linarith [h.size p hp,h.pos,h.radius_pos]

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {X : FlatCover F Ω} {p : Ω}
  {t : ℝ} (H : PuncturedLine X P p t)

noncomputable def PuncturedLine.cuspScale : CuspScale P := H.axis.choose_spec.cuspScale

theorem PuncturedLine.core_subset_depthRegion {T : ℝ} (hT : 0 ≤ T) :
    core P (sizeScale P.card t) (gapScale P.card t) ⊆ depthRegion P H.cuspScale.ε H.cuspScale.R T := by
  intro x hx
  unfold depthRegion
  rw [mem_truncated]
  have he : H.cuspScale.ε * Real.exp (-T) ≤ H.cuspScale.ε :=
    mul_le_of_le_one_right H.cuspScale.ε_pos.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hT))
  have hr : H.cuspScale.R ≤ H.cuspScale.R * Real.exp T :=
    le_mul_of_one_le_right H.cuspScale.R_pos.le (Real.one_le_exp_iff.mpr hT)
  exact ⟨hx.1.trans hr,fun p hp => he.trans (hx.2 p hp)⟩

end ZilberPink.Energy.Cut

namespace ZilberPink.Energy.Cutoff.CuspScale

theorem uniformDensity_mul_distance {P : Finset ℂ} (B : CuspScale P) {K : ℝ} (hK : 0 ≤ K)
    (x : ℂ) (hx : x ∉ P) :
    0 ≤ K * B.uniformDensity x ∧ (K * B.uniformDensity x) * Metric.infDist x P ≤ K := by
  refine ⟨mul_nonneg hK (B.uniformDensity_nonneg x),?_⟩
  rw [mul_assoc]
  apply mul_le_of_le_one_right hK
  rw [uniformDensity,inv_mul_le_iff₀ (B.uniformSpeed_pos hx),mul_one]
  exact (B.distance_le x).trans (B.speed_le_uniformSpeed x)

end ZilberPink.Energy.Cutoff.CuspScale
