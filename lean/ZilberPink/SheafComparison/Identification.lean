import ZilberPink.DomainConjugation
import ZilberPink.NegativeWeight

/-!
# Changing the reference lattice and relabeling a flag

Left multiplication changes the marking. Right multiplication identifies
the standard filtrations for two choices of labels. Together they induce
a homeomorphism of domain quotients preserving relative holomorphic
germs and regularity, including at points with stabilizer.
-/

namespace ZilberPink.Coordinates.DomainQuotient

open Set Topology Filter
open scoped Matrix.Norms.Elementwise

variable {r : ℕ} {w w' : ℤ} {a b : Fin r → ℤ}
    {Q Q' : Matrix (Fin r) (Fin r) ℚ} {Γ Γ' : Subgroup (RationalChange r)}
    {D : Set (polarizedFrames w a Q)} {D' : Set (polarizedFrames w' b Q')}
    {R : Mat r}

/-- The relabeling is independent of the flag frame. -/
theorem step_mul_relabel (hr : ∀ p, step b R p = step a 1 p) (A : Mat r) (p : ℤ) :
    step b (A * R) p = step a A p := by
  calc
    _ = A.mulVec '' step b R p := columnSpace_mul _ _ _
    _ = A.mulVec '' step a 1 p := by rw [hr]
    _ = step a (A * 1) p := (columnSpace_mul _ _ _).symm
    _ = step a A p := by rw [mul_one]

theorem step_inv_relabel (hR : R.det ≠ 0) (hr : ∀ p, step b R p = step a 1 p) (p : ℤ) :
    step a R⁻¹ p = step b 1 p := by
  rw [← step_mul_relabel hr R⁻¹, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hR)]

namespace Identification

/-- The frame homeomorphism acts by two fixed matrices. -/
def ActsByFrame (E : Identification Γ D Γ' D') (e : RationalChange r) (R : Mat r) : Prop :=
  ∀ B, (E.frame B).val.val = e.l * B.val.val * R

variable {E : Identification Γ D Γ' D'} {e : RationalChange r}
    {A : Set (DomainQuotient Γ D)} {A' : Set (DomainQuotient Γ' D')}
    {x : DomainQuotient Γ D} {x' : DomainQuotient Γ' D'} {k : ℕ}

theorem ActsByFrame.symm (h : E.ActsByFrame e R) (hR : R.det ≠ 0) :
    E.symm.ActsByFrame e⁻¹ R⁻¹ := by
  intro C
  change (E.frame.symm C).val.val = e.v * C.val.val * R⁻¹
  have he := h (E.frame.symm C)
  rw [E.frame.apply_symm_apply] at he
  rw [he, ← mul_assoc, ← mul_assoc, e.vl, one_mul, mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hR), mul_one]

theorem ActsByFrame.pullback (h : E.ActsByFrame e R) (ha : MapsTo E.homeo A A') (hx : E.homeo x = x')
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {v : DomainQuotient Γ' D' → F}
    (hv : Holomorphic A' x' v) : Holomorphic A x (v ∘ E.homeo) := by
  obtain ⟨C, hc, f, hf, he⟩ := hv
  obtain ⟨B, rfl⟩ := E.frame.surjective C
  let L := (sandwich e.l R).toContinuousLinearMap
  refine ⟨B, E.homeo.injective ((E.homeo_project B).trans (hc.trans hx.symm)), f ∘ L,
    hf.comp_of_eq (L.analyticAt _) (h B).symm, ?_⟩
  filter_upwards [(E.frame.continuous.tendsto B).eventually he] with T ht hT
  change f (e.l * T.val.val * R) = v (E.homeo (project T))
  rw [← h T, E.homeo_project]
  exact ht (E.homeo_project T ▸ ha hT)

private theorem ActsByFrame.regular_of (h : E.ActsByFrame e R) (hR : R.det ≠ 0)
    (ha : MapsTo E.homeo A A') (hb : MapsTo E.homeo.symm A' A)
    (hx : E.homeo x = x') (hr : Regular A' x' k) : Regular A x k := by
  have hx' : E.symm.homeo x' = x := hx ▸ E.homeo.symm_apply_apply x
  obtain ⟨f, g, hf, hg, hf₀, hg₀, hi, hj, hh⟩ := hr
  refine ⟨f ∘ E.homeo, E.homeo.symm ∘ g, h.pullback ha hx hf, E.homeo.symm.continuous.continuousAt.comp hg,
    (congrArg f hx).trans hf₀, (congrArg E.homeo.symm hg₀).trans hx', ?_, ?_, ?_⟩
  · filter_upwards [hi] with t ht
    refine ⟨hb ht.1, ?_⟩
    simpa only [Function.comp_apply, E.homeo.apply_symm_apply] using ht.2
  · rw [← hx] at hj
    filter_upwards [(E.homeo.continuous.tendsto x).eventually hj] with y hy hm
    simp only [Function.comp_apply, hy (ha hm), E.homeo.symm_apply_apply]
  · exact fun v hv => hh (v ∘ E.homeo.symm) ((h.symm hR).pullback hb hx' hv)

theorem ActsByFrame.regular_iff (h : E.ActsByFrame e R) (hR : R.det ≠ 0)
    (he : E.homeo '' A = A') (hx : E.homeo x = x') :
    Regular A x k ↔ Regular A' x' k := by
  have ha : MapsTo E.homeo A A' := image_subset_iff.mp he.le
  have hb : MapsTo E.homeo.symm A' A := by
    rw [← he]
    rintro _ ⟨y, hy, rfl⟩
    rwa [E.homeo.symm_apply_apply]
  have hx' : E.symm.homeo x' = x := hx ▸ E.homeo.symm_apply_apply x
  have hi : R⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hR
  exact ⟨(h.symm hR).regular_of hi hb ha hx', h.regular_of hR ha hb hx⟩

end Identification

private theorem frameMap (e : RationalChange r) (R : Mat r)
    (h : MapsTo (fun A => e.l * A * R) (frames D) (frames D')) :
    ∃ f : D → D', Continuous f ∧ ∀ B, (f B).val.val = e.l * B.val.val * R := by
  have hm (B : D) : ∃ C : D', C.val.val = e.l * B.val.val * R := by
    obtain ⟨C, hC, he⟩ := h ⟨B.val, B.property, rfl⟩
    exact ⟨⟨C, hC⟩, he⟩
  choose f hf using hm
  refine ⟨f, ?_, hf⟩
  apply IsInducing.subtypeVal.continuous_iff.mpr
  apply IsInducing.subtypeVal.continuous_iff.mpr
  change Continuous (fun B => (f B).val.val)
  simp only [hf]
  exact (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul continuous_const

private theorem relabel_class (e : RationalChange r) (hr : ∀ p, step b R p = step a 1 p)
    {B C : D} {B' C' : D'} (hB : B'.val.val = e.l * B.val.val * R)
    (hC : C'.val.val = e.l * C.val.val * R) (h : project (Γ := Γ) B = project C) :
    project (Γ := e.conjugateGroup Γ) B' = project C' := by
  obtain ⟨g, hg, hf⟩ := (PolarizedQuotient.mk_eq_iff Γ B.val C.val).mp (congrArg Subtype.val h)
  apply Subtype.ext
  apply (PolarizedQuotient.mk_eq_iff _ B'.val C'.val).mpr
  refine ⟨e * g * e⁻¹, (e.conj_mem_conjugateGroup Γ g).mpr hg, fun p => ?_⟩
  have hs (T A : Mat r) : step a (T * A) p = T.mulVec '' step a A p :=
    columnSpace_mul _ _ _
  have he : (e * g * e⁻¹).l * e.l = e.l * g.l := by
    rw [← RationalChange.mul_l, inv_mul_cancel_right, RationalChange.mul_l]
  rw [hB, hC, step_mul_relabel hr, step_mul_relabel hr, ← hs, ← mul_assoc, he, mul_assoc, hs, hs, hs, hf]

/-- The domains may have different labels and polarizations. -/
theorem exists_frame_identification (e : RationalChange r) (hR : R.det ≠ 0)
    (hr : ∀ p, step b R p = step a 1 p)
    (h : (fun A => e.l * A * R) '' frames D = frames D')
    (hl : IsQuotientMap (project (Γ := Γ) (D := D)))
    (hu : IsQuotientMap (project (Γ := e.conjugateGroup Γ) (D := D'))) :
    ∃ E : Identification Γ D (e.conjugateGroup Γ) D', E.ActsByFrame e R := by
  have left (A : Mat r) : e⁻¹.l * (e.l * A * R) * R⁻¹ = A := by
    rw [RationalChange.inv_l, ← mul_assoc, ← mul_assoc, e.vl, one_mul, mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hR), mul_one]
  obtain ⟨f, cf, hf⟩ := frameMap e R (D := D) (D' := D') (by
    intro A hA
    rw [← h]
    exact ⟨A, hA, rfl⟩)
  obtain ⟨g, cg, hg⟩ := frameMap e⁻¹ R⁻¹ (D := D') (D' := D) (by
    rw [← h]
    rintro _ ⟨A, hA, rfl⟩
    simpa only [left] using hA)
  have hgf (B : D) : g (f B) = B := by
    apply Subtype.ext
    apply Subtype.ext
    rw [hg, hf, left]
  have hfg (C : D') : f (g C) = C := by
    apply Subtype.ext
    apply Subtype.ext
    rw [hf, hg, RationalChange.inv_l, ← mul_assoc, ← mul_assoc, e.lv, one_mul, mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hR), mul_one]
  let F : D ≃ₜ D' := ⟨⟨f, g, hgf, hfg⟩, cf, cg⟩
  refine ⟨⟨F, ?_, hl, hu⟩, hf⟩
  intro B C
  refine ⟨fun hp => ?_, relabel_class e hr (hf B) (hf C)⟩
  have hh := relabel_class e⁻¹ (step_inv_relabel hR hr) (hg (f B)) (hg (f C)) hp
  rw [RationalChange.inv_conjugateGroup, hgf, hgf] at hh
  exact hh

end ZilberPink.Coordinates.DomainQuotient
