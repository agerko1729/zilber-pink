import ZilberPink.DirichletIterationPrice

/-!
# Pulling the energy density back to the reference plane
-/

namespace ZilberPink.Energy.Dirichlet.Deformation

open Function Filter Set Matrix Cut Hermitian Dilatation MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {U : Set ℂ} (B : Deformation U)

def ratio := coefficient (fun p : Point => B.e p.1 p.2)

theorem det_pos (t z : ℂ) : 0 < (fderiv ℝ (B.e t) z).det := by
  let L := fderiv ℝ (B.e t) z
  have hu (a : ℂ) (ha : ‖a‖ = 1) : ‖L a-a‖ ≤ 1/16 := by
    have ht := (L-ContinuousLinearMap.id ℝ ℂ).le_opNorm a
    rw [ha,mul_one] at ht
    exact ht.trans (B.bound t z)
  have hv (a : ℂ) (ha : ‖a‖ = 1) : |(L a).re-a.re| ≤ 1/16 ∧ |(L a).im-a.im| ≤ 1/16 :=
    ⟨(Complex.abs_re_le_norm (L a-a)).trans (hu a ha),(Complex.abs_im_le_norm (L a-a)).trans (hu a ha)⟩
  obtain ⟨h₁,h₂⟩ := hv 1 norm_one
  obtain ⟨h₃,h₄⟩ := hv Complex.I Complex.norm_I
  simp only [Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,sub_zero] at h₁ h₂ h₃ h₄
  have ha : 1/2 ≤ (L 1).re := by linarith [(abs_le.mp h₁).1]
  have hd : 1/2 ≤ (L Complex.I).im := by linarith [(abs_le.mp h₄).1]
  have ht := mul_le_mul ha hd (by norm_num) (by linarith)
  have hs := mul_le_mul h₂ h₃ (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hs
  change 0 < L.det
  rw [Dilatation.det_eq,wedge]
  linarith only [ht,hs,le_abs_self ((L 1).im*(L Complex.I).re)]

theorem geometry {t : ℂ} (ht : t ∈ U) (z : ℂ) :
    let L := fderiv ℝ (B.e t) z
    antiCoeff L = B.ratio (t,z) * linearCoeff L ∧
    Smooth B.ratio (t,z) ∧ Smooth (1-B.ratio * star B.ratio)⁻¹ (t,z) := by
  let L := fderiv ℝ (B.e t) z
  let g := fun p : Point => B.e p.1 p.2
  have h := B.joint t ht z
  have hd : 0 < L.det := B.det_pos t z
  rw [det_coeff] at hd
  have hlt : ‖antiCoeff L‖ < ‖linearCoeff L‖ := by
    by_contra! he
    exact not_lt_of_ge (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) he _)) hd
  have hn : linearCoeff L ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hlt)
  obtain ⟨ha,hb⟩ := spatial_coeffs h
  have hW : W Z g (t,z) ≠ 0 := by rw [ha]; exact mul_ne_zero (by norm_num) hn
  have he : antiCoeff L = B.ratio (t,z) * linearCoeff L := by
    rw [ratio,coefficient,Pi.mul_apply,Pi.inv_apply,ha,hb]
    change antiCoeff L = 2 * antiCoeff L * (2 * linearCoeff L)⁻¹ * linearCoeff L
    field_simp
  have hu : ‖B.ratio (t,z)‖ < 1 := by
    rw [he,norm_mul] at hlt
    exact lt_of_mul_lt_mul_right (by simpa only [one_mul] using hlt) (norm_nonneg (linearCoeff L))
  have hs : Smooth B.ratio (t,z) := (h.W _).mul ((h.W _).inv hW)
  refine ⟨he,hs,((Smooth.const 1).sub (hs.mul hs.conj)).inv ?_⟩
  intro h0
  have he' : 1 = B.ratio (t,z) * star (B.ratio (t,z)) := sub_eq_zero.mp h0
  have hh := congrArg norm he'
  rw [norm_one,norm_mul,norm_star] at hh
  nlinarith only [hh,hu,norm_nonneg (B.ratio (t,z))]

variable {F Ω : Type} [Group F] [TopologicalSpace Ω] {r : ℕ}
  {X : FlatCover F Ω} {ρ : F →* Mat r} (A : FlatMetric X ρ) (s : ℂ)

def load (z : ℂ) := |(fderiv ℝ (B.e s) z).det| * (B.reference A s).baseDensity (B.e s z)

theorem total_load {K : Set ℂ} (hk : MeasurableSet K) :
    (B.reference A s).total (B.domains K s) = ∫ z in K, B.load A s z :=
  integral_image_eq_integral_abs_det_fderiv_smul volume hk
    (fun z _ => ((B.smooth s).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
    (B.e s).injective.injOn _

theorem load_field (hs : s ∈ U) {S : Sheet X} {z v : ℂ} (hz : z ∈ S.region)
    {H : Point → Mat r} (hH : MetricGerm H (v,z)) (he : ∀ y, H (v,y) = A.value (S.lift y))
    {μ : Point → ℂ} (hμ : μ (v,z) = B.ratio (s,z)) :
    B.load A s z = (Dirichlet.density H μ Z (v,z)).re := by
  let f := B.e s
  let M := fun y => H (v,f.symm y)
  let T := moveSheet S f
  have ht : f z ∈ T.region := mem_image_of_mem _ hz
  have hh := ((B.reference A s).local_lift T.lift ((T.cont _ ht).continuousAt (T.open_region.mem_nhds ht))
    ((T.open_region.eventually_mem ht).mono T.proj)).2.symm
  have hM : (B.reference A s).value ∘ T.lift = M := funext fun y => (he (f.symm y)).symm
  have hp : MetricGerm M (f z) := by
    have hv : MetricGerm (fun y => H (v,y)) (f.symm (f z)) := by rw [f.symm_apply_apply]; exact hH.spa
    exact hv.reparam (B.inv s)
  have hg : (fun y => H (v,y)) = M ∘ f := funext fun y => by simp [M]
  rw [load,abs_of_pos (B.det_pos s z),hh,hM,Z,density_slice hH.smooth,hg]
  symm
  exact density_comp hp ((B.smooth s).differentiable (by simp) z) (by rw [hμ]; exact (B.geometry hs z).1)

end
end ZilberPink.Energy.Dirichlet.Deformation
