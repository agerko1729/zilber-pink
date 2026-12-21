import ZilberPink.FlatFormTransverse
import ZilberPink.VariationGauge
import ZilberPink.BKUAnchorMonodromyRank

/-!
# The velocity of an adapted curve in the generic group
-/

namespace ZilberPink.Coordinates.Variation

open Filter Tensor
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {i : X} {g : Vec d → X} {G : Set (Mat r)} {F : Vec d → Mat r}

theorem exists_frameDerivative_in_group (hG : RationalGroup G)
    (hF : ∀ j k, AnalyticAt ℂ (fun t => F t j k) 0)
    (h : ∀ᶠ t in 𝓝 0, g t ∈ V.patch i ∧ (F t).det ≠ 0 ∧
      (∀ p, step V.label (F t) p = step V.label (V.H i (g t)) p) ∧
      hodgeTorus V.weight V.label (V.H i (g t)) ⊆ G) (v : Vec d) :
    ∃ T ∈ lieSpace hG, frameDerivative F v - T ∈ parabolicSpace V.label (F 0) := by
  obtain ⟨D⟩ := exists_lineDetector hG
  obtain ⟨hi,h₀,he,ht⟩ := h.self_of_nhds
  have hb := V.polarized i _ hi
  have hs := h.mono fun t hh =>
    (weight_zero_iff_filtered (V.polarized _ _ hh.1) D.integral.real hh.2.1 hh.2.2.1).mp
      (D.balanced_of_torus (V.polarized _ _ hh.1) hh.2.2.2)
  obtain ⟨A,hA,ha,hg,hm⟩ := D.exists_triangular_lift hG hb.basis hF h₀ he
    (D.balanced_of_torus hb ht) hs
  exact ⟨tangent A v,tangent_mem_lie hA ha hg v,frameDerivative_sub_mem_parabolic hF h₀ hA ha hm v⟩

end ZilberPink.Coordinates.Variation

namespace ZilberPink.Fuchsian.FlatForm

open Function Set Filter Coordinates Matrix LogDegree AffineLine PlaneVariation PuncturedLine PlaneFlag
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {A : ℂ → Mat r} {V : Variation (model P) r} {R : Realization V A}

theorem Adapted.parabolic_iff (h : Adapted R (fun _ => 1)) (x : Space P) (S : Mat r) :
    R.C x (coord x) * S * (R.C x (coord x))⁻¹ ∈ parabolicSpace V.label 1 ↔
      S ∈ parabolicSpace V.label (V.H x x) := by
  let C := R.C x (coord x)
  have hu : IsUnit C.det := isUnit_iff_ne_zero.mpr (R.det x)
  have he : ∀ p, step V.label C⁻¹ p = step V.label (V.H x x) p := by
    simpa only [flat,mul_one,line_coord] using (h.flat_steps x).self_of_nhds.2
  rw [← parabolicSpace_eq_of_step_eq he]
  change C * S * C⁻¹ ∈ parabolic V.label 1 ↔ S ∈ parabolic V.label C⁻¹
  rw [← lowerCoordinates_eq_zero_iff _ _ _ (by simp), ← lowerCoordinates_eq_zero_iff _ _ _ (C.isUnit_nonsing_inv_det hu)]
  have hh : lowerCoordinates V.label 1 (C*S*C⁻¹) = lowerCoordinates V.label C⁻¹ S := by
    funext ij
    change ((1:Mat r)⁻¹ * (C*S*C⁻¹) * 1) _ _ = ((C⁻¹)⁻¹ * S * C⁻¹) _ _
    rw [inv_one,one_mul,mul_one,nonsing_inv_nonsing_inv _ hu]
  rw [hh]

theorem Adapted.velocity (h : Adapted R (fun _ => 1)) (x : Space P) :
    ∃ T ∈ lieSpace (V.rational_genericGroup (smooth P) x),
      (R.C x (coord x))⁻¹ * A (coord x) * R.C x (coord x) - T ∈
        parabolicSpace V.label (V.H x x) := by
  let z := coord x
  let C := R.C x z
  let F := flat R (fun _ => 1) x
  let J := center z
  let g := line P ∘ J
  have hF : AnalyticAt ℂ F z := (analytic_inverse (analytic_frame R x) (R.det x)).fun_mul analyticAt_const
  have hJ : J 0 = z := center_zero _
  have hg : (model P).Plot g := ((line_curve P) z (coord_notMem x)).plot
  have hg₀ : g 0 = x := by simp only [g,Function.comp_apply,hJ,z,line_coord]
  have hn := (V.exists_genericGroup_near (smooth P) (V.openPatch x x (V.covers x))).1
  have hn' : (model P).Near (g 0) (fun y => y ∈ V.patch x ∧ V.markedGroup x y ⊆ V.genericGroup x) := by
    rw [hg₀]
    unfold Variation.GroupGerm at hn
    exact hn.mono fun t ht => ht (mem_univ t)
  have hh : ∀ᶠ t in 𝓝 0, g t ∈ V.patch x ∧ ((F ∘ J) t).det ≠ 0 ∧
      (∀ p, step V.label ((F ∘ J) t) p = step V.label (V.H x (g t)) p) ∧
      hodgeTorus V.weight V.label (V.H x (g t)) ⊆ V.genericGroup x := by
    filter_upwards [hg.eventually_of_near hn',(tendsto_center z).eventually (h.flat_steps x),
      (tendsto_center z).eventually (R.equation_near x)] with t ht hf hd
    refine ⟨ht.1,?_,hf.2,(torus_le_pointGroup _ _ _).trans ht.2⟩
    simpa only [F,Function.comp_apply,flat,mul_one] using
      ((R.C x (J t)).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hd.1)).ne_zero
  let v : Vec 1 := fun _ => 1
  let e (i j : Fin r) := (ContinuousLinearMap.proj i : Vec r →L[ℂ] ℂ).comp (col j)
  have ha (i j : Fin r) : AnalyticAt ℂ (fun t => (F ∘ J) t i j) 0 :=
    ((e i j).analyticAt _).comp (hF.comp_of_eq (analytic_center z) hJ)
  let H := V.rational_genericGroup (smooth P) x
  obtain ⟨T,ht,hp⟩ := V.exists_frameDerivative_in_group H ha hh v
  let π : Vec 1 →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  have hπ : HasFDerivAt J π 0 := π.hasFDerivAt.const_add z
  have hD : HasDerivAt F (-(C⁻¹ * A z)) (J 0) := by
    rw [hJ]
    have hz : deriv (fun _ : ℂ => (1:Mat r)) (coord x) = 0 := (hasDerivAt_const _ _).deriv
    simpa only [hz,mul_one,zero_sub,mul_neg] using
      (flat_derivative (T := fun _ => 1) R x analyticAt_const)
  have he : tangent (F ∘ J) v = -(C⁻¹ * A z) := by
    ext i j
    have hd := ((e i j).hasFDerivAt.comp 0 (hD.hasFDerivAt.comp 0 hπ)).fderiv
    change fderiv ℂ ((e i j) ∘ F ∘ J) 0 v = _
    rw [hd]
    change e i j ((1:ℂ) • (-(C⁻¹ * A z))) = _
    rw [one_smul]
    rfl
  have hf₀ : (F ∘ J) 0 = C⁻¹ := by simp only [Function.comp_apply,F,flat,hJ,mul_one,C]
  have hs := hh.self_of_nhds.2.2.1
  rw [hg₀] at hs
  rw [parabolicSpace_eq_of_step_eq hs,frameDerivative_apply,he,hf₀,
    nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (R.det x)),neg_mul] at hp
  refine ⟨-T,(lieSpace H).neg_mem ht,?_⟩
  simpa only [neg_sub,sub_neg_eq_add,add_comm] using
    (parabolicSpace V.label (V.H x x)).neg_mem hp

end
end ZilberPink.Fuchsian.FlatForm
