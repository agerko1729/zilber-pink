import ZilberPink.PolarizedSlice
import ZilberPink.ModelRegularGerm

/-!
# Holomorphic transitions on the polarized quotient

At any point where two slice charts overlap, their transition
maps extend holomorphically to the ambient matrix spaces. This
compares the subset germs of arbitrary quotient images.
-/

namespace ZilberPink.Coordinates.PolarizedQuotient

open Set Filter Topology ComplexGerms
open scoped Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {Γ : Subgroup (RationalChange r)}
  (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
  {C D : polarizedFrames w a Q}

include hQ in
private theorem exists_linear_move (heq : mk Γ C = mk Γ D) :
    ∃ L : Mat r →L[ℂ] Mat r, L C.val = D.val ∧
      ∀ B : polarizedFrames w a Q, ∃ T : polarizedFrames w a Q,
        T.val = L B.val ∧ mk Γ T = mk Γ B := by
  obtain ⟨e, he, hf⟩ := (mk_eq_iff Γ C D).mp heq
  let A := e.l * C.val
  have hA : IsUnit A.det := by
    rw [show A = e.l * C.val from rfl, Matrix.det_mul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero e.det_left_ne_zero C.property.1)
  let L := LinearMap.toContinuousLinearMap
    ((LinearMap.mulRight ℂ D.val).comp ((LinearMap.mulRight ℂ A⁻¹).comp (LinearMap.mulLeft ℂ e.l)))
  have h₀ : L C.val = D.val := by
    change A * A⁻¹ * D.val = D.val
    rw [Matrix.mul_nonsing_inv _ hA, one_mul]
  refine ⟨L, h₀, fun B => ?_⟩
  have hg (p : ℤ) : step a (L B.val) p = e.l.mulVec '' step a B.val p := by
    have hd : step a D.val p = step a A p := (hf p).trans (columnSpace_mul _ _ _).symm
    calc
      _ = (e.l * B.val * A⁻¹).mulVec '' step a D.val p := columnSpace_mul _ _ _
      _ = step a ((e.l * B.val * A⁻¹) * A) p := by rw [hd]; exact (columnSpace_mul _ _ _).symm
      _ = _ := by rw [mul_assoc, Matrix.nonsing_inv_mul _ hA, mul_one]; exact columnSpace_mul _ _ _
  have hm : L B.val ∈ polarizedFrames w a Q := by
    obtain ⟨hb, H, hH, hB⟩ := B.property
    refine ⟨?_, e.l * H, hH.of_rational_isometry hH e (hQ e he), fun p => ?_⟩
    · change (e.l * B.val * A⁻¹ * D.val).det ≠ 0
      simp only [Matrix.det_mul]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero e.det_left_ne_zero hb)
        (A.isUnit_nonsing_inv_det hA).ne_zero) D.property.1
    · rw [hg, hB]
      exact (columnSpace_mul _ _ _).symm
  exact ⟨⟨L B.val, hm⟩, rfl, ((mk_eq_iff Γ B _).mpr ⟨e, he, hg⟩).symm⟩

variable {U W : Set (Mat r)} {R : sliceDomain C U} {S : sliceDomain D W}

/-- The transition on the two slices agrees with an ambient
holomorphic germ and preserves the class in the quotient. -/
structure IsSliceTransition (Γ : Subgroup (RationalChange r)) (R : sliceDomain C U)
    (S : sliceDomain D W) (f : Mat r → Mat r) : Prop where
  analytic : AnalyticAt ℂ f R.val
  center : f R.val = S.val
  maps : ∀ᶠ v in 𝓝 R.val, ∀ T : sliceDomain C U, T.val = v →
    ∃ E : sliceDomain D W, E.val = f v ∧ sliceClass Γ D W E = sliceClass Γ C U T

include hQ in
theorem exists_sliceTransition (hD : IsSliceChart Γ D W)
    (h : sliceClass Γ C U R = sliceClass Γ D W S) :
    ∃ f, IsSliceTransition Γ R S f := by
  obtain ⟨L, hl, hm⟩ := exists_linear_move hQ h
  let F := L.comp (LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ C.val))
  have h₀ : F R.val = D.val * S.val := hl
  let f := LowerGauge.sliceCoordinates a D.val ∘ F
  have hf : AnalyticAt ℂ f R.val := (hD.analytic S).comp_of_eq (F.analyticAt _) h₀
  have hn := hD.normalizes S
  rw [nhds_subtype] at hn
  obtain ⟨O, hO, ho⟩ := mem_comap.mp hn
  have hO' : O ∈ 𝓝 (F R.val) := by rwa [h₀]
  have hh : ∀ᶠ v in 𝓝 R.val, ∀ T : sliceDomain C U, T.val = v →
      ∃ E : sliceDomain D W, E.val = f v ∧ sliceClass Γ D W E = sliceClass Γ C U T := by
    filter_upwards [F.continuous.continuousAt.preimage_mem_nhds hO'] with v hv T ht
    subst v
    obtain ⟨B, hb, he⟩ := hm (sliceFrame C U T)
    have hh : B.val ∈ O := by rwa [hb]
    obtain ⟨E, hE, he'⟩ := ho (a := B) hh
    refine ⟨E, ?_, he'.trans he⟩
    rwa [hb] at hE
  obtain ⟨E, he, heq⟩ := hh.self_of_nhds R rfl
  exact ⟨f, hf, he.symm.trans (congrArg Subtype.val (hD.isOpenEmbedding.injective (heq.trans h))), hh⟩

private theorem IsSliceTransition.maps_preimage {f g : Mat r → Mat r}
    (hf : IsSliceTransition Γ R S f) (hg : IsSliceTransition Γ S R g)
    (hC : IsSliceChart Γ C U) (A : Set (PolarizedQuotient w a Q Γ)) :
    ∀ᶠ v in 𝓝 R.val, v ∈ slicePreimage Γ C U A → f v ∈ slicePreimage Γ D W A ∧ g (f v) = v := by
  have ht : Tendsto f (𝓝 R.val) (𝓝 S.val) := by simpa only [hf.center] using hf.analytic.continuousAt.tendsto
  filter_upwards [hf.maps, ht.eventually hg.maps] with v hm hn hv
  obtain ⟨T, hT, he⟩ := hv
  obtain ⟨E, hE, heq⟩ := hm T he
  obtain ⟨P, hP, hpq⟩ := hn E hE
  have hp : P = T := hC.isOpenEmbedding.injective (hpq.trans heq)
  exact ⟨⟨E, show sliceClass Γ D W E ∈ A by rwa [heq], hE⟩, hP.symm.trans (hp ▸ he)⟩

include hQ in
/-- Local coordinates of any subset of the quotient in overlapping
charts define biholomorphic germs, so regularity is chart-independent. -/
theorem biholomorphicAt_slicePreimage (hC : IsSliceChart Γ C U) (hD : IsSliceChart Γ D W)
    (h : sliceClass Γ C U R = sliceClass Γ D W S) (A : Set (PolarizedQuotient w a Q Γ)) :
    BiholomorphicAt (slicePreimage Γ C U A) R.val (slicePreimage Γ D W A) S.val := by
  obtain ⟨f, hf⟩ := exists_sliceTransition hQ hD h
  obtain ⟨g, hg⟩ := exists_sliceTransition hQ hC h.symm
  exact ⟨f, g, hf.analytic, hg.analytic, hf.center, hg.center,
    hf.maps_preimage hg hC A, hg.maps_preimage hf hD A⟩

/-- Regularity tested in one of the open slice charts of the quotient. -/
def RegularInSlice (A : Set (PolarizedQuotient w a Q Γ)) (x : PolarizedQuotient w a Q Γ)
    (k : ℕ) : Prop :=
  ∃ (C : polarizedFrames w a Q) (U : Set (Mat r)) (R : sliceDomain C U),
    IsSliceChart Γ C U ∧ sliceClass Γ C U R = x ∧ RegularAt (slicePreimage Γ C U A) R.val k

include hQ in
theorem regularInSlice_iff (hC : IsSliceChart Γ C U) (R : sliceDomain C U)
    (A : Set (PolarizedQuotient w a Q Γ)) (k : ℕ) :
    RegularInSlice A (sliceClass Γ C U R) k ↔ RegularAt (slicePreimage Γ C U A) R.val k := by
  constructor
  · rintro ⟨D, W, S, hD, he, hs⟩
    exact (biholomorphicAt_slicePreimage hQ hD hC he A).regularAt hs
  · exact fun h => ⟨C, U, R, hC, rfl, h⟩

end ZilberPink.Coordinates.PolarizedQuotient

namespace ZilberPink.Coordinates.Variation

open PolarizedQuotient ComplexGerms Set
open scoped Matrix.Norms.Elementwise Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
  {M : ProjectiveModel X n} (V : Variation M r)
  {Γ : Subgroup (RationalChange r)} {z : X} (hΓ : V.monodromyGroup z ≤ Γ)

/-- For a torsion-free group of integral isometries, regularity
of the chosen period image in the quotient charts is exactly
regularity of its full lifted slice at the identity. -/
theorem regularInSlice_chosenPeriodMap_iff
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hfree : ∀ e ∈ Γ, IsOfFinOrder e → e = 1)
    (C : polarizedFrames V.weight V.label (V.Q z)) (Y : Subvariety X) (k : ℕ) :
    RegularInSlice (forget Γ ⁻¹' (V.chosenPeriodMap hΓ '' (Y : Set X))) (PolarizedQuotient.mk Γ C) k ↔
      RegularAt (flagSlice V.label (V.chosenImage hΓ Y) C.val) 1 k := by
  obtain ⟨U, hU⟩ := exists_openEmbedding_slice Γ hQ hI hfree C
  let R : sliceDomain C U := ⟨1, ⟨by simp, fun _ _ _ => rfl, by simp⟩, hU.one_mem⟩
  have hc : sliceClass Γ C U R = PolarizedQuotient.mk Γ C :=
    congrArg (PolarizedQuotient.mk Γ) (Subtype.ext (mul_one _))
  rw [← hc, regularInSlice_iff hQ hU, V.slicePreimage_chosenPeriodMap hΓ hQ]
  let S := flagSlice V.label (V.chosenImage hΓ Y) C.val
  have h : BiholomorphicAt (S ∩ U) 1 S 1 := by
    refine ⟨id, id, analyticAt_id, analyticAt_id, rfl, rfl,
      .of_forall fun _ hv => ⟨hv.1, rfl⟩, ?_⟩
    filter_upwards [hU.isOpen.mem_nhds hU.one_mem] with v hv hs
    exact ⟨⟨hs, hv⟩, rfl⟩
  exact h.regularAt_iff k

end ZilberPink.Coordinates.Variation
