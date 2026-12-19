import ZilberPink.WeilEnergyDisk
import ZilberPink.MotionCuspUniform
import ZilberPink.MotionCusp
import ZilberPink.YXCompact
import ZilberPink.ZVMap

/-!
# Energy of the Weil metric on a punctured plane

The integral is bounded in terms of rank and the number of punctures,
even for configurations in which punctures approach one another.
-/

namespace ZilberPink.Coordinates.Variation

open Matrix Energy Hermitian PathCover Filter Set Function
open scoped Matrix.Norms.Elementwise Topology ComplexOrder

noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x : X}

open MeasureTheory Metric

theorem exists_weilMetric_area_bound (r : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
      (V : Variation M r) {x : X} {G Ω : Type} [Group G] [TopologicalSpace Ω]
      {Z : FlatCover G Ω} (A : WeilMarking Z M x) (P : Finset ℂ), Z.base = (P : Set ℂ)ᶜ →
      IntegrableOn (V.weilMetric A).baseDensity Z.base ∧
      (V.weilMetric A).total Z.base ≤ K*(P.card : ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := DiskMetric.exists_cartan_bound r
  refine ⟨320*C,by positivity,?_⟩
  intro X _ n M V x G Ω _ _ Z A P hP
  let F := V.weilMetric A
  have hb := h V.weight V.label (V.Q x)
  rcases P.eq_empty_or_nonempty with rfl | hn
  · have hz : Z.base = univ := by simpa using hP
    have he (z : ℂ) : F.baseDensity z = 0 := by
      refine le_antisymm ?_ (F.baseDensity_nonneg z)
      by_contra! hp
      let R := 1 + 2*C/F.baseDensity z
      have hr : 1 < R := lt_add_of_pos_right _ (by positivity)
      let T := fun t : ℂ => z + (R : ℂ)*t
      have hT (t) : HasDerivAt T R t := by simpa [T] using ((hasDerivAt_id' t).const_mul (R:ℂ)).const_add z
      have hd : ‖deriv T 0‖ = R := by rw [(hT 0).deriv,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
      have hh := V.bound_weilMetric_disk A hb (T := T) (by rw [hz]; exact mapsTo_univ _ _)
        (fun t _ => (hT t).differentiableAt.differentiableWithinAt)
        (norm_pos_iff.mp (hd.symm ▸ (zero_lt_one.trans hr)))
      rw [show T 0 = z by simp [T],hd, inv_pow, ← div_eq_mul_inv] at hh
      have ha : F.baseDensity z * R^2 ≤ 2*C := (le_div_iff₀ (by positivity)).mp hh
      have hu : F.baseDensity z * R = F.baseDensity z + 2*C := by dsimp [R]; field_simp
      have hv := mul_le_mul_of_nonneg_left (show R ≤ R^2 by nlinarith only [hr]) hp.le
      linarith only [hu,hv,ha,hp]
    change IntegrableOn F.baseDensity Z.base ∧ F.total Z.base ≤ _
    simp [FlatMetric.total,funext he]
  obtain ⟨B⟩ := Cutoff.CuspScale.nonempty_of_nonempty hn
  have hg (z : ℂ) (hz : z ∈ Z.base) : F.baseDensity z ≤ 2*C*B.uniformDensity z^2 := by
    have ht : z ∉ P := by rw [hP] at hz; exact hz
    obtain ⟨T,hT,hm,hd,he⟩ := B.exists_uniform_disk ht
    have hn : deriv T 0 ≠ 0 := norm_pos_iff.mp (he.symm ▸ B.uniformSpeed_pos ht)
    have hp := V.bound_weilMetric_disk A hb (hP.symm ▸ hm) hd hn
    rw [hT,he] at hp
    exact hp
  have hi := B.uniform_area.1.const_mul (2*C)
  have hme := Z.open_base.measurableSet
  have hf : IntegrableOn F.baseDensity Z.base := by
    refine hi.integrableOn.mono' (F.continuousOn_density.aestronglyMeasurable hme) ?_
    filter_upwards [ae_restrict_mem hme] with z hz
    rw [Real.norm_of_nonneg (F.baseDensity_nonneg z)]
    exact hg z hz
  refine ⟨hf,?_⟩
  calc
    F.total Z.base ≤ ∫ z in Z.base, 2*C*B.uniformDensity z^2 := setIntegral_mono_on hf hi.integrableOn hme hg
    _ ≤ ∫ z, 2*C*B.uniformDensity z^2 := setIntegral_le_integral hi (.of_forall fun _ => by positivity)
    _ ≤ _ := by
      rw [integral_const_mul]
      linarith only [mul_le_mul_of_nonneg_left B.uniform_area.2 hC.le]

end
end ZilberPink.Coordinates.Variation
