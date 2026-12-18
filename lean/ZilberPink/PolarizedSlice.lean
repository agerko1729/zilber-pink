import ZilberPink.ChosenPolarization
import ZilberPink.FlagSlice
import Mathlib.GroupTheory.OrderOfElement

/-!
# Local coordinates on the polarized quotient

An integral isometry fixing a polarized flag has finite order.
If the central flag has trivial stabilizer in the chosen group,
its lowering slice projects homeomorphically onto an open
neighborhood in the polarized quotient.
-/

namespace ZilberPink.Coordinates.PolarizedQuotient

open Set Filter Topology
open scoped Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  (Γ : Subgroup (RationalChange r))
  (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
  (hI : ∀ e ∈ Γ, e.integral)

private theorem one_image (S : Set (Vec r)) : (1 : RationalChange r).l.mulVec '' S = S := by
  rw [RationalChange.one_l, show (1 : Mat r).mulVec = id from funext Matrix.one_mulVec, image_id]

include hQ hI in
theorem isOfFinOrder_of_stabilizes (C : polarizedFrames w a Q) {e : RationalChange r}
    (he : e ∈ Γ) (hf : ∀ p, e.l.mulVec '' step a C.val p = step a C.val p) : IsOfFinOrder e := by
  have hp (n : ℕ) (p : ℤ) : (e ^ n).l.mulVec '' step a C.val p = step a C.val p := by
    induction n with
    | zero => rw [pow_zero, one_image]
    | succ n ih =>
      rw [pow_succ, show e ^ n * e = (e ^ n).comp e from rfl, RationalChange.comp_image, hf, ih]
  apply finite_powers.mp
  apply (finite_integralFlagStabilizer C.property).subset
  rintro _ ⟨n, rfl⟩
  exact ⟨hI _ (Γ.pow_mem he n), hQ _ (Γ.pow_mem he n), hp n⟩

variable (C : polarizedFrames w a Q) (U : Set (Mat r))

/-- The parameter space has the subspace topology of the matrix space. -/
abbrev sliceDomain := flagSlice a (polarizedFrames w a Q) C.val ∩ U

noncomputable def sliceFrame (R : sliceDomain C U) : polarizedFrames w a Q :=
  ⟨C.val * R.val, R.property.1.2.2⟩

noncomputable def sliceClass (R : sliceDomain C U) : PolarizedQuotient w a Q Γ :=
  mk Γ (sliceFrame C U R)

theorem center_mem_range_sliceClass (h : 1 ∈ U) : mk Γ C ∈ range (sliceClass Γ C U) := by
  have hm : 1 ∈ sliceDomain C U := ⟨⟨by simp, fun _ _ _ => rfl, by simp⟩, h⟩
  exact ⟨⟨1, hm⟩, congrArg (mk Γ) (Subtype.ext (mul_one _))⟩

/-- At each frame of the chart the gauge gives local analytic coordinates. -/
structure IsSliceChart : Prop where
  isOpen : IsOpen U
  one_mem : 1 ∈ U
  isOpenEmbedding : IsOpenEmbedding (sliceClass Γ C U)
  analytic (R : sliceDomain C U) : AnalyticAt ℂ (LowerGauge.sliceCoordinates a C.val) (C.val * R.val)
  normalizes (R : sliceDomain C U) :
    ∀ᶠ B in 𝓝 (sliceFrame C U R), ∃ T : sliceDomain C U,
      T.val = LowerGauge.sliceCoordinates a C.val B.val ∧ sliceClass Γ C U T = mk Γ B

private theorem isOpenMap_of_normalizes
    (hq : IsOpenMap (mk (w := w) (a := a) (Q := Q) Γ))
    (hi : Function.Injective (sliceClass Γ C U))
    (ha : ∀ R : sliceDomain C U, AnalyticAt ℂ (LowerGauge.sliceCoordinates a C.val) (C.val * R.val))
    (hn : ∀ R : sliceDomain C U, ∀ᶠ B in 𝓝 (sliceFrame C U R), ∃ T : sliceDomain C U,
      T.val = LowerGauge.sliceCoordinates a C.val B.val ∧ sliceClass Γ C U T = mk Γ B) :
    IsOpenMap (sliceClass Γ C U) := by
  intro W ho
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp ho
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨R, hR, rfl⟩
  obtain ⟨T, ht, he⟩ := (hn R).self_of_nhds
  have hh : LowerGauge.sliceCoordinates a C.val (C.val * R.val) ∈ O := by
    rw [hi he] at ht
    exact ht ▸ hR
  have h : ∀ᶠ B in 𝓝 (sliceFrame C U R), mk Γ B ∈ sliceClass Γ C U '' (Subtype.val ⁻¹' O) := by
    filter_upwards [hn R, (continuous_subtype_val.tendsto (sliceFrame C U R)).eventually
      ((ha R).continuousAt.preimage_mem_nhds (hO.mem_nhds hh))] with B hB hb
    obtain ⟨S, hs, he⟩ := hB
    exact ⟨S, show S.val ∈ O by rwa [hs], he⟩
  exact mem_of_superset (hq.image_mem_nhds h) (image_preimage_subset _ _)

include hQ hI in
theorem exists_sliceChart_of_stabilizer
    (hf : ∀ e ∈ Γ, (∀ p, e.l.mulVec '' step a C.val p = step a C.val p) → e = 1) :
    ∃ U, IsSliceChart Γ C U := by
  obtain ⟨P, hP, T, hT, hPT⟩ := mem_nhds_prod_iff.mp
    (eventually_integralFlagTransports_subset C.property C.property)
  let g := LowerGauge.sliceCoordinates a C.val
  have hg := LowerGauge.eventually_sliceCoordinates a C.property.1
  have ha := (LowerGauge.analytic_sliceCoordinates a C.property.1).eventually_analyticAt
  obtain ⟨D, hD, hd, hc⟩ := mem_nhds_iff.mp (inter_mem (inter_mem hP hT) (ha.and hg))
  let U := (fun R : Mat r => C.val * R) ⁻¹' D
  have ho : IsOpen U := hd.preimage (continuous_const.mul continuous_id)
  have h₁ : 1 ∈ U := by simpa [U] using hc
  have hi : Function.Injective (sliceClass Γ C U) := by
    intro R S h
    obtain ⟨e, he, heq⟩ := (mk_eq_iff Γ _ _).mp h
    have he' : e ∈ integralFlagTransports a Q Q C.val C.val :=
      hPT (a := (C.val * R.val, C.val * S.val)) ⟨(hD R.property.2).1.1, (hD S.property.2).1.2⟩
        R.property.1.2.2 S.property.1.2.2 ⟨hI e he, hQ e he, fun p => (heq p).symm⟩
    rw [hf e he he'.2.2] at heq
    refine Subtype.ext (LowerGauge.eq_of_lower_step_eq C.property.1 R.property.1.1 S.property.1.1
      R.property.1.2.1 S.property.1.2.1 ?_)
    exact fun p => (one_image _).symm.trans (heq p).symm
  have han (R : sliceDomain C U) : AnalyticAt ℂ g (C.val * R.val) := (hD R.property.2).2.1
  have hn (R : sliceDomain C U) : ∀ᶠ B in 𝓝 (sliceFrame C U R), ∃ T : sliceDomain C U,
      T.val = g B.val ∧ sliceClass Γ C U T = mk Γ B := by
    obtain ⟨h₀, hl, he⟩ := (hD R.property.2).2.2
    have hr : g (C.val * R.val) = R.val :=
      LowerGauge.eq_of_lower_step_eq C.property.1 h₀ R.property.1.1 hl R.property.1.2.1 he
    have hU : U ∈ 𝓝 (g (C.val * R.val)) := by rw [hr]; exact ho.mem_nhds R.property.2
    have hc := continuous_subtype_val.tendsto (sliceFrame C U R)
    filter_upwards [hc.eventually (hd.mem_nhds R.property.2),
      hc.eventually ((han R).continuousAt.preimage_mem_nhds hU)] with B hB hu
    obtain ⟨h₀, hl, he⟩ := (hD hB).2.2
    obtain ⟨_, H, hH, heH⟩ := B.property
    have hp : C.val * g B.val ∈ polarizedFrames w a Q :=
      ⟨by rw [Matrix.det_mul]; exact mul_ne_zero C.property.1 h₀, H, hH, fun p => (he p).trans (heH p)⟩
    refine ⟨⟨g B.val, ⟨h₀, hl, hp⟩, hu⟩, rfl, (mk_eq_iff Γ _ B).mpr ⟨1, Γ.one_mem, ?_⟩⟩
    exact fun p => (he p).symm.trans (one_image _).symm
  have hq := isOpenQuotientMap (w := w) (a := a) Γ hQ
  have hh : Continuous (sliceFrame C U) := (continuous_const.mul continuous_subtype_val).subtype_mk _
  exact ⟨U, ho, h₁, .of_continuous_injective_isOpenMap (hq.continuous.comp hh) hi
    (isOpenMap_of_normalizes Γ C U hq.isOpenMap hi han hn), han, hn⟩

include hQ hI in
theorem exists_openEmbedding_slice (hfree : ∀ e ∈ Γ, IsOfFinOrder e → e = 1)
    (C : polarizedFrames w a Q) : ∃ U, IsSliceChart Γ C U :=
  exists_sliceChart_of_stabilizer Γ hQ hI C
    (fun e he hf => hfree e he (isOfFinOrder_of_stabilizes Γ hQ hI C he hf))

/-- Coordinates of a subset of the quotient in this chart. -/
def slicePreimage (A : Set (PolarizedQuotient w a Q Γ)) : Set (Mat r) :=
  Subtype.val '' (sliceClass Γ C U ⁻¹' A)

end ZilberPink.Coordinates.PolarizedQuotient

namespace ZilberPink.Coordinates.Variation

open PolarizedQuotient Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
  {M : ProjectiveModel X n} (V : Variation M r)
  {Γ : Subgroup (RationalChange r)} {z : X} (hΓ : V.monodromyGroup z ≤ Γ)

/-- The full lifted period image gives exactly the local coordinates of
the chosen period image inside the polarized quotient. -/
theorem slicePreimage_chosenPeriodMap
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (C : polarizedFrames V.weight V.label (V.Q z)) (U : Set (Mat r)) (Y : Subvariety X) :
    slicePreimage Γ C U (forget Γ ⁻¹' (V.chosenPeriodMap hΓ '' (Y : Set X))) =
      flagSlice V.label (V.chosenImage hΓ Y) C.val ∩ U := by
  ext R
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨⟨T.property.1.1, T.property.1.2.1, ⟨C.val * T.val, T.property.1.2.2.1⟩, hT, rfl⟩, T.property.2⟩
  · rintro ⟨⟨hd, hl, h⟩, hU⟩
    have hm : R ∈ sliceDomain C U := ⟨⟨hd, hl, V.chosenImage_polarized hΓ hQ Y h⟩, hU⟩
    refine ⟨⟨R, hm⟩, ?_, rfl⟩
    obtain ⟨B, hB, he⟩ := h
    have hb : B = ⟨C.val * R, hm.1.2.2.1⟩ := Subtype.ext he
    rw [hb] at hB
    exact hB

end ZilberPink.Coordinates.Variation
