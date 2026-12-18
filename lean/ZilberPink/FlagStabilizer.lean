import ZilberPink.PolarizedSlice

/-!
# The stabilizer of a polarized flag

For a group of integral isometries the flag stabilizer is
finite. Its elements act holomorphically near the identity
in the lowering slice and preserve every quotient preimage.
-/

namespace ZilberPink.Coordinates.PolarizedQuotient

open Filter Set
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem one_step_image (a : Fin r → ℤ) (B : Mat r) (p : ℤ) :
    (1 : RationalChange r).l.mulVec '' step a B p = step a B p := by
  rw [RationalChange.one_l, show (1 : Mat r).mulVec = id from funext Matrix.one_mulVec, image_id]

noncomputable def flagStabilizer (Γ : Subgroup (RationalChange r)) (C : polarizedFrames w a Q) :
    Subgroup (RationalChange r) where
  carrier := {e | e ∈ Γ ∧ ∀ p, e.l.mulVec '' step a C.val p = step a C.val p}
  one_mem' := ⟨Γ.one_mem, one_step_image a C.val⟩
  mul_mem' := by
    intro e f he hf
    refine ⟨Γ.mul_mem he.1 hf.1, fun p => ?_⟩
    rw [show e * f = e.comp f from rfl, RationalChange.comp_image, hf.2, he.2]
  inv_mem' := by
    intro e he
    refine ⟨Γ.inv_mem he.1, fun p => ?_⟩
    calc
      _ = e⁻¹.l.mulVec '' (e.l.mulVec '' step a C.val p) := by rw [he.2]
      _ = _ := by
        rw [← RationalChange.comp_image, show e⁻¹.comp e = 1 from inv_mul_cancel e, one_step_image]

variable {Γ : Subgroup (RationalChange r)}
  (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
  (hI : ∀ e ∈ Γ, e.integral) (C : polarizedFrames w a Q)

include hQ hI in
theorem finite_flagStabilizer : Finite (flagStabilizer Γ C) := by
  have h : (flagStabilizer Γ C : Set (RationalChange r)) ⊆ integralFlagTransports a Q Q C.val C.val :=
    fun e he => ⟨hI e he.1, hQ e he.1, he.2⟩
  exact ((finite_integralFlagStabilizer C.property).subset h).to_subtype

include hQ hI in
theorem eventually_mk_eq_iff_stabilizer :
    ∀ᶠ t in 𝓝 (C, C), mk Γ t.1 = mk Γ t.2 ↔ ∃ e : flagStabilizer Γ C,
      ∀ p, step a t.2.val p = e.val.l.mulVec '' step a t.1.val p := by
  have hc : Continuous (fun t : polarizedFrames w a Q × polarizedFrames w a Q => (t.1.val, t.2.val)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  filter_upwards [(hc.tendsto (C, C)).eventually
    (eventually_integralFlagTransports_subset C.property C.property)] with t ht
  rw [mk_eq_iff]
  constructor
  · rintro ⟨e, he, hf⟩
    have hm : e ∈ integralFlagTransports a Q Q C.val C.val :=
      ht t.1.property t.2.property ⟨hI e he, hQ e he, fun p => (hf p).symm⟩
    exact ⟨⟨e, he, hm.2.2⟩, hf⟩
  · rintro ⟨e, hf⟩
    exact ⟨e.val, e.property.1, hf⟩

variable {C} {A : Set (PolarizedQuotient w a Q Γ)}

include hQ in
theorem mem_slicePreimage_of_transport {B : polarizedFrames w a Q}
    (hB : mk Γ B ∈ A) {e : RationalChange r} (he : e ∈ Γ)
    {R : Mat r} (hd : R.det ≠ 0) (hl : ∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j)
    (hs : ∀ p, step a (C.val * R) p = e.l.mulVec '' step a B.val p) :
    R ∈ slicePreimage Γ C univ A := by
  obtain ⟨_, H, hH, hb⟩ := B.property
  have hm : C.val * R ∈ polarizedFrames w a Q := by
    refine ⟨by rw [Matrix.det_mul]; exact mul_ne_zero C.property.1 hd,
      e.l * H, hH.of_rational_isometry hH e (hQ e he), fun p => ?_⟩
    rw [hs, hb]
    exact (columnSpace_mul _ _ _).symm
  let T : sliceDomain C univ := ⟨R, ⟨hd, hl, hm⟩, mem_univ _⟩
  have hh : mk Γ B = sliceClass Γ C univ T := (mk_eq_iff Γ _ _).mpr ⟨e, he, hs⟩
  exact ⟨T, show sliceClass Γ C univ T ∈ A from hh ▸ hB, rfl⟩

include hQ in
theorem exists_stabilizer_germ (e : flagStabilizer Γ C) (A : Set (PolarizedQuotient w a Q Γ)) :
    ∃ f : Mat r → Mat r, AnalyticAt ℂ f 1 ∧ f 1 = 1 ∧
      ∀ᶠ R in 𝓝 1, R ∈ slicePreimage Γ C univ A → f R ∈ slicePreimage Γ C univ A ∧
        ∀ p, step a (C.val * f R) p = e.val.l.mulVec '' step a (C.val * R) p := by
  let L := e.val.l * C.val
  have hL : IsUnit L.det := by
    rw [show L = e.val.l * C.val from rfl, Matrix.det_mul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero e.val.det_left_ne_zero C.property.1)
  let F := LinearMap.toContinuousLinearMap
    ((LinearMap.mulRight ℂ C.val).comp ((LinearMap.mulRight ℂ L⁻¹).comp (LinearMap.mulLeft ℂ L)))
  have h₀ : F 1 = C.val := by
    change L * 1 * L⁻¹ * C.val = C.val
    rw [mul_one, Matrix.mul_nonsing_inv _ hL, one_mul]
  let f := LowerGauge.sliceCoordinates a C.val ∘ F
  have hf : AnalyticAt ℂ f 1 := (LowerGauge.analytic_sliceCoordinates a C.property.1).comp_of_eq
    (F.analyticAt 1) h₀
  refine ⟨f, hf, by simp only [f, Function.comp_apply, h₀, LowerGauge.sliceCoordinates_self a C.property.1], ?_⟩
  have ht : Tendsto F (𝓝 1) (𝓝 C.val) := by simpa only [h₀] using F.continuous.tendsto 1
  filter_upwards [ht.eventually (LowerGauge.eventually_sliceCoordinates a C.property.1)] with R hr hm
  have he (p : ℤ) : step a (C.val * f R) p = e.val.l.mulVec '' step a (C.val * R) p := by
    have hc : step a C.val p = step a L p := (e.property.2 p).symm.trans (columnSpace_mul _ _ _).symm
    calc
      _ = step a (F R) p := hr.2.2 p
      _ = (L * R * L⁻¹).mulVec '' step a C.val p := columnSpace_mul _ _ _
      _ = step a ((L * R * L⁻¹) * L) p := by rw [hc]; exact (columnSpace_mul _ _ _).symm
      _ = _ := by
        rw [mul_assoc, Matrix.nonsing_inv_mul _ hL, mul_one, show L = e.val.l * C.val from rfl, mul_assoc]
        exact columnSpace_mul _ _ _
  refine ⟨?_, he⟩
  obtain ⟨T, hT, rfl⟩ := hm
  exact mem_slicePreimage_of_transport hQ (B := sliceFrame C univ T) hT e.property.1 hr.1 hr.2.1 he

end ZilberPink.Coordinates.PolarizedQuotient
