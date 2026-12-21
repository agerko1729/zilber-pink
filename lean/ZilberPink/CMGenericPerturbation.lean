import ZilberPink.GradingLieNormalizer
import ZilberPink.GradeProjection
import ZilberPink.ExpProduct

/-!
# Perturbing a semisimple direction in a matrix Lie algebra

Near a matrix whose adjoint action has disjoint kernel and range,
every element of the Lie algebra is conjugate by a small exponential
to a small commuting deformation. The deformed centralizer can only
shrink. The hypotheses hold for the imaginary Hodge grading.
-/

namespace ZilberPink.Coordinates.CMGeneric

open Set Module Filter GradeProjection NormedSpace
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {A : Mat r} {L : Submodule ℂ (Mat r)}

theorem grade_disjoint (w : ℤ) (a : Fin r → ℤ) {B : Mat r} (hb : B.det ≠ 0) :
    let D := bracket (Complex.I • grade w a B)
    Disjoint D.range D.ker := by
  let D := bracket (grade w a B)
  have h (T : Mat r) : bracket (Complex.I • grade w a B) T = Complex.I • D T := by
    change _ * T - T * _ = Complex.I • (_ * T - T * _)
    rw [smul_mul_assoc,mul_smul_comm,smul_sub]
  apply Submodule.disjoint_def.mpr
  rintro T ⟨U,hU⟩ hT
  rw [LinearMap.mem_ker,h,smul_eq_zero] at hT
  have hz := hT.resolve_left Complex.I_ne_zero
  rw [h,←map_smul] at hU
  apply sandwich_inj (isUnit_iff_ne_zero.mpr hb)
  ext i j
  rw [map_zero,Matrix.zero_apply]
  by_cases he : a i = a j
  · rw [←hU,bracket_coord w a hb,he,sub_self,mul_zero,Int.cast_zero,zero_mul]
  have ht := bracket_coord w a hb T i j
  change bracket (grade w a B) T = 0 at hz
  rw [hz,map_zero,Matrix.zero_apply] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left (Int.cast_ne_zero.mpr (by omega))

private theorem decompose (hd : Disjoint (bracket A).range (bracket A).ker)
    (ha : A ∈ L) (hL : GradingLie.Closed L) (V : L) :
    ∃ X : L, ∃ Y ∈ L, bracket A Y = 0 ∧ Y - bracket A X = V := by
  let D : L →ₗ[ℂ] L := ((bracket A).comp L.subtype).codRestrict L (fun X => hL _ ha _ X.property)
  have hi : Disjoint D.range D.ker := by
    apply Submodule.disjoint_def.mpr
    rintro Z ⟨X,rfl⟩ hZ
    apply Subtype.ext
    exact Submodule.disjoint_def.mp hd _ ⟨X.val,rfl⟩ (congrArg Subtype.val hZ)
  have he : D.range ⊔ D.ker = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := Submodule.finrank_sup_add_finrank_inf_eq D.range D.ker
    rwa [hi.eq_bot,finrank_bot,add_zero,D.finrank_range_add_finrank_ker] at h
  obtain ⟨_,⟨X,rfl⟩,Y,hY,h⟩ := Submodule.mem_sup.mp (show V ∈ D.range ⊔ D.ker by rw [he];trivial)
  refine ⟨-X,Y,Y.property,congrArg Subtype.val hY,?_⟩
  have h' := congrArg Subtype.val h
  change bracket A X.val + Y.val = V.val at h'
  simpa only [Submodule.coe_neg,map_neg,sub_neg_eq_add,add_comm] using h'

/-- Injectivity on the old range persists. The commutator with
the old matrix is in that range and still commutes with the deformation. -/
theorem centralizer_shrinks (hd : Disjoint (bracket A).range (bracket A).ker) :
    ∀ᶠ Y : Mat r in 𝓝 0, Commute A Y → ∀ T, Commute (A+Y) T → Commute A T := by
  let S := (bracket A).range
  let μ := ContinuousLinearMap.mul ℂ (Mat r)
  let D := fun U => (μ U - μ.flip U).comp S.subtypeL
  have hi : Function.Injective (D A) := by
    apply (injective_iff_map_eq_zero (D A)).mpr
    intro T hT
    exact Subtype.ext (Submodule.disjoint_def.mp hd _ T.property hT)
  have ht : Tendsto (fun Y => D (A + Y)) (𝓝 0) (𝓝 (D A)) := by
    have hD : Continuous D := (μ.continuous.sub μ.flip.continuous).clm_comp continuous_const
    have hc : Continuous (fun T => D (A + T)) := hD.comp (continuous_const.add continuous_id)
    simpa only [add_zero] using hc.tendsto 0
  filter_upwards [ht (ContinuousLinearMap.isOpen_injective.mem_nhds hi)] with Y hY he T h
  have hA : Commute (A+Y) A := (Commute.refl A).add_left he.symm
  have hc : Commute (A+Y) (bracket A T) := (hA.mul_right h).sub_right (h.mul_right hA)
  let Z : S := ⟨bracket A T,⟨T,rfl⟩⟩
  have hz : D (A+Y) Z = 0 := sub_eq_zero.mpr hc.eq
  have he' : Z = 0 := hY (hz.trans (map_zero _).symm)
  exact sub_eq_zero.mp (congrArg Subtype.val he')

private theorem hasFDerivAt_exp_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℂ] Mat r) : HasFDerivAt (fun t => exp (L t)) L 0 := by
  have h : HasFDerivAt exp (1 : Mat r →L[ℂ] Mat r) (L 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  exact h.comp 0 L.hasFDerivAt

/-- Both the conjugating Lie element and the commuting displacement
may be required to belong to arbitrarily small neighborhoods. -/
theorem eventually_conjugate (hd : Disjoint (bracket A).range (bracket A).ker)
    (ha : A ∈ L) (hL : GradingLie.Closed L)
    {U : Set L} (hU : U ∈ 𝓝 0) {W : Set (Mat r)} (hW : W ∈ 𝓝 0) :
    ∀ᶠ T : L in 𝓝 ⟨A,ha⟩, ∃ X ∈ U, ∃ Y ∈ W, Commute A Y ∧
      exp (X.val) * (A+Y) * (exp X.val)⁻¹ = T.val := by
  let K := L ⊓ (bracket A).ker
  let X := L.subtypeL.comp (ContinuousLinearMap.fst ℂ L K)
  let Y := K.subtypeL.comp (ContinuousLinearMap.snd ℂ L K)
  let F := fun t => exp (X t) * (A + Y t) * exp ((-X) t)
  have hf : AnalyticAt ℂ F 0 :=
    (((exp_analytic _).comp (X.analyticAt _)).fun_mul (analyticAt_const.fun_add (Y.analyticAt _))).fun_mul
      ((exp_analytic _).comp ((-X).analyticAt _))
  have hz : F 0 = A := by simp [F]
  have hm (t) : F t ∈ L := by
    have hx : exp (X t) ∈ normalizer L := by
      simpa only [one_smul] using (exp_mem_normalizer (hL (X t) t.1.property) 1)
    change exp (X t) * (A + Y t) * exp (-(X t)) ∈ L
    rw [Matrix.exp_neg]
    exact hx.2 _ (L.add_mem ha t.2.property.1)
  have hd' (t) : fderiv ℂ F 0 t = Y t - bracket A (X t) := by
    have h := ((hasFDerivAt_exp_linear X).fun_mul' (Y.hasFDerivAt.const_add A)).fun_mul'
      (hasFDerivAt_exp_linear (-X))
    have e := DFunLike.congr_fun h.fderiv t
    change fderiv ℂ F 0 t = (exp (X 0) * (A + Y 0)) * (-X t) +
      (exp (X 0) * Y t + X t * (A + Y 0)) * exp ((-X) 0) at e
    rw [map_zero,map_zero,map_zero,exp_zero,one_mul,one_mul,add_zero,mul_one,mul_neg] at e
    rw [e]
    change _ = Y t - (A * X t - X t * A)
    abel
  obtain ⟨p,hp⟩ := L.subtype.exists_leftInverse_of_injective L.ker_subtype
  let P := LinearMap.toContinuousLinearMap p
  have hP (t : L) : P t.val = t := DFunLike.congr_fun hp t
  let g := P ∘ F
  have hg : AnalyticAt ℂ g 0 := (P.analyticAt _).comp hf
  have hg₀ : g 0 = ⟨A,ha⟩ := by rw [show g 0 = P (F 0) from rfl,hz]; exact hP ⟨A,ha⟩
  have hr : (fderiv ℂ g 0).toLinearMap.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro T
    obtain ⟨Z,V,hV,hv,he⟩ := decompose hd ha hL T
    let t : L × K := ⟨Z,⟨V,hV,hv⟩⟩
    refine ⟨t,?_⟩
    change fderiv ℂ (P ∘ F) 0 t = T
    have ee : fderiv ℂ g 0 t = P (fderiv ℂ F 0 t) :=
      DFunLike.congr_fun (P.hasFDerivAt.comp 0 hf.differentiableAt.hasFDerivAt).fderiv t
    exact ee.trans ((congrArg P ((hd' t).trans he)).trans (hP T))
  have ht : Filter.map g (𝓝 0) = 𝓝 (g 0) := hg.hasStrictFDerivAt.map_nhds_eq_of_surj hr
  rw [hg₀] at ht
  rw [←ht,eventually_map]
  have h₁ : ∀ᶠ t : L × K in 𝓝 0, t.1 ∈ U := continuous_fst.continuousAt hU
  have h₂ : ∀ᶠ t : L × K in 𝓝 0, Y t ∈ W := (Y.continuous.tendsto 0) (by rwa [map_zero])
  filter_upwards [h₁,h₂] with t hX hY
  refine ⟨t.1,hX,Y t,hY,sub_eq_zero.mp t.2.property.2,?_⟩
  rw [←Matrix.exp_neg]
  exact (congrArg Subtype.val (hP ⟨F t,hm t⟩)).symm

end
end ZilberPink.Coordinates.CMGeneric
