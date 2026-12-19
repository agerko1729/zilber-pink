import ZilberPink.DirichletIterationLoad
import ZilberPink.DirichletExhaustTail

/-!
# Uniform distortion on every measurable part of a base
-/

namespace ZilberPink.Energy.Dirichlet.Deformation

open Function Filter Set Matrix Cut Hermitian Dilatation MeasureTheory
open scoped Topology ContDiff
noncomputable section

def still : Deformation univ where
  e _ := Homeomorph.refl _
  smooth _ := contDiff_id
  inv _ := contDiff_id
  bound _ z := by change ‖fderiv ℝ id z - _‖ ≤ _; rw [fderiv_id,sub_self,norm_zero]; norm_num
  joint _ _ _ := .of_forall fun _ => contDiffAt_snd
  holo _ _ _ := differentiableAt_const _

theorem ratio_still : still.ratio = 0 := by
  funext ⟨t,z⟩
  have h := (still.geometry (mem_univ t) z).1
  change antiCoeff (fderiv ℝ id z) = still.ratio (t,z) * linearCoeff (fderiv ℝ id z) at h
  rw [fderiv_id] at h
  norm_num [antiCoeff,linearCoeff] at h
  exact h.symm

variable {F Ω : Type} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {U K : Set ℂ}
    (B : Deformation U) (H : FlatMetric X ρ) (s : ℂ)

theorem load_still {z : ℂ} (hz : z ∈ X.base) : still.load H s z = H.baseDensity z := by
  obtain ⟨p,hp⟩ := X.onto ⟨z,hz⟩
  have he : X.z p = z := congrArg Subtype.val hp
  subst z
  have ht := (still.reference H s).baseDensity_eq p
  change (still.reference H s).baseDensity (X.z p) = Hermitian.density (H.localForm p) (X.z p) at ht
  rw [← H.baseDensity_eq] at ht
  change |(fderiv ℝ id (X.z p)).det| * (still.reference H s).baseDensity (X.z p) = _
  rw [fderiv_id,Dilatation.det_eq,ht]
  simp [wedge]

theorem total_still (hk : MeasurableSet K) (hK : K ⊆ X.base) :
    (still.reference H s).total (still.domains K s) = H.total K := by
  rw [total_load _ _ _ hk]
  exact setIntegral_congr_fun hk (fun _ hz => load_still H s (hK hz))

omit [Group F] in
theorem forward_two : (B.marking X s).forward.Bounded 2 := by
  have h := (B.marking X s).bounded_of_near (show (1:ℝ)/16 ≤ 1/4 by norm_num) (fun z _ => B.bound s z)
  exact fun z hz => (h z hz).trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))

theorem load_nonneg (z : ℂ) : 0 ≤ B.load H s z :=
  mul_nonneg (abs_nonneg _) ((B.reference H s).baseDensity_nonneg _)

theorem load_le {z : ℂ} (hz : z ∈ X.base) : B.load H s z ≤ 2 * H.baseDensity z := by
  let M := B.marking X s
  let L := fderiv ℝ (B.e s) z
  let N := fderiv ℝ (B.e s).symm (B.e s z)
  have ht : B.e s z ∈ (B.covers X s).base := mem_image_of_mem _ hz
  have hi := M.inverse_derivative ht
  change (fderiv ℝ (B.e s) ((B.e s).symm (B.e s z))).comp N = _ at hi
  rw [(B.e s).symm_apply_apply] at hi
  have he (w : ℂ) : L (N w) = w := DFunLike.congr_fun hi w
  have hd : |L.det| * |N.det| = 1 := by
    rw [← abs_mul,Dilatation.det_eq N,← wedge_map,he,he]
    simp [wedge]
  have h := M.backward.density_le H ht
  change (B.reference H s).baseDensity (B.e s z) ≤ ‖N‖^2 * H.baseDensity ((B.e s).symm (B.e s z)) at h
  rw [(B.e s).symm_apply_apply] at h
  have hl : ‖N‖^2 ≤ 2 * |N.det| := M.bounded_backward (B.forward_two s) _ ht
  calc
    _ ≤ |L.det| * (2 * |N.det| * H.baseDensity z) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right hl (H.baseDensity_nonneg _))) (abs_nonneg _)
    _ = (|L.det| * |N.det|) * (2 * H.baseDensity z) := by ring
    _ = _ := by rw [hd,one_mul]

theorem le_load {z : ℂ} (hz : z ∈ X.base) : H.baseDensity z ≤ 2 * B.load H s z := by
  let M := B.marking X s
  let L := B.reference H s
  have he : H.baseDensity z = (M.forward.pull L).baseDensity z :=
    density_eq_of_near _ _ hz (.of_forall fun _ _ _ => rfl)
  rw [he]
  exact (M.forward.density_le L hz).trans
    ((mul_le_mul_of_nonneg_right (B.forward_two s z hz) (L.baseDensity_nonneg _)).trans_eq (mul_assoc ..))

theorem distortion (hk : MeasurableSet K) (hK : K ⊆ X.base) (hi : IntegrableOn H.baseDensity K)
    (hm : IntegrableOn (B.reference H s).baseDensity (B.domains K s)) :
    (B.reference H s).total (B.domains K s) ≤ 2*H.total K ∧
      H.total K ≤ 2*(B.reference H s).total (B.domains K s) := by
  have hh : IntegrableOn (B.load H s) K :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hk
      (fun z _ => ((B.smooth s).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
      (B.e s).injective.injOn _).mp hm
  rw [B.total_load H s hk,FlatMetric.total,← integral_const_mul,← integral_const_mul]
  exact ⟨setIntegral_mono_on hh (hi.const_mul _) hk (fun _ hz => B.load_le H s (hK hz)),
    setIntegral_mono_on hi (hh.const_mul _) hk (fun _ hz => B.le_load H s (hK hz))⟩

theorem compact_distortion (hc : IsCompact K) (hk : K ⊆ X.base) :
    (B.reference H s).total (B.domains K s) ≤ 2*H.total K ∧
      H.total K ≤ 2*(B.reference H s).total (B.domains K s) :=
  B.distortion H s hc.isClosed.measurableSet hk (H.integrableOn hc hk)
    ((B.reference H s).integrableOn (hc.image (B.e s).continuous) (image_mono hk))

theorem tail_le (hc : IsClosed K) (hi : IntegrableOn H.baseDensity X.base) :
    (B.reference H s).total ((B.covers X s).base \ B.domains K s) ≤ 2 * H.total (X.base \ K) := by
  change (B.reference H s).total (B.e s '' X.base \ B.e s '' K) ≤ _
  rw [← image_diff (B.e s).injective]
  exact (B.distortion H s (X.open_base.measurableSet.diff hc.measurableSet) diff_subset (hi.mono_set diff_subset)
    ((B.integrable hi s).mono_set (image_mono diff_subset))).1

end
end ZilberPink.Energy.Dirichlet.Deformation
