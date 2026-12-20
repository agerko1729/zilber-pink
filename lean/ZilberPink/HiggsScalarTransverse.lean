import ZilberPink.HiggsGermConnection

/-!
# The connection matrix in a filtration-adapted frame
-/

namespace ZilberPink.Fuchsian.Realization

open Set Matrix Filter Coordinates AffineLine PlaneVariation
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {A : ℂ → Mat r} {a : Fin r → ℤ}
    (C : Realization V A)

theorem filtration_disk_near (x : Space P) :
    ∀ᶠ t in 𝓝 (coord x), ∀ p, C.filtration (line P t) p = (C.C x t).mulVec '' step V.label (V.H x (line P t)) p := by
  have hh := (V.openPatch x x (V.covers x)).and (C.overlap x)
  rw [← line_coord x] at hh
  filter_upwards [(line_curve P).near (coord_notMem x) hh,
    P.finite_toSet.isClosed.isOpen_compl.eventually_mem (coord_notMem x)] with t ht hn p
  rw [line_coord] at ht
  let y := line P t
  have hy : coord y = t := coord_line hn
  have hv := ht.2 ht.1
  change C.C y (coord y) * (V.transition (V.covers y) ht.1).l = C.C x (coord y) at hv
  change (C.C y (coord y)).mulVec '' step V.label (V.H y y) p = _
  rw [← V.transition_step (V.covers y) ht.1,Set.image_image]
  simp only [mulVec_mulVec,hv]
  rw [hy]

theorem lowers_of_adapted (ha : ∀ x p, C.filtration x p = step a 1 p) (x : Space P) :
    A (coord x) ∈ endFiltration a 1 (-1) := by
  intro p v hv
  let z := coord x
  let M := C.C x
  let L : Mat r →L[ℂ] Vec r := LinearMap.toContinuousLinearMap
    { toFun := fun B => B.mulVec v, map_add' := fun _ _ => add_mulVec .., map_smul' := fun _ _ => smul_mulVec .. }
  let f := fun t => L ((M t)⁻¹)
  have hh : ∀ᶠ t in 𝓝 z, HasDerivAt f (L (-(M t)⁻¹ * A t)) t := by
    filter_upwards [C.equation_near x] with t ht
    have he : HasDerivAt (fun s => (M s)⁻¹) (-(M t)⁻¹ * A t) t := by
      apply (inverse_derivative ht.2 ht.1).congr_deriv
      simp only [M,mul_assoc,neg_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht.1),mul_one]
    exact L.hasFDerivAt.comp_hasDerivAt t he
  have hf : AnalyticAt ℂ f z := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (hh.mono fun _ h => h.differentiableAt)
  have he : ∀ᶠ t in 𝓝 z, f t ∈ step V.label ((V.H x ∘ line P) t) p := by
    filter_upwards [C.filtration_disk_near x,C.equation_near x] with t ht hd
    rw [← ha (line P t),ht p] at hv
    obtain ⟨w,hw,he⟩ := hv
    change (C.C x t)⁻¹.mulVec v ∈ _
    rw [← he,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd.1),one_mulVec]
    exact hw
  have hk := HiggsGerm.derivative (HiggsGerm.horizontal V x).self_of_nhds hf he
  rw [hh.self_of_nhds.deriv,Function.comp_apply,line_coord] at hk
  have hr : -(A z).mulVec v ∈ step a 1 (p-1) := by
    rw [← ha x]
    refine ⟨_,hk,?_⟩
    change (M z).mulVec ((-(M z)⁻¹ * A z).mulVec v) = _
    rw [mulVec_mulVec,← mul_assoc,mul_neg,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (C.det x)),
      neg_mul,one_mul,neg_mulVec]
  have hn := (stepSpace _ _ _).neg_mem hr
  rw [neg_neg] at hn
  exact hn

end
end ZilberPink.Fuchsian.Realization
