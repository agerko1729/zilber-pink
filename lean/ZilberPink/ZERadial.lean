import ZilberPink.ZESector

/-!
# Truncating a sector

Translation treats a finite puncture. Radial inversion
carries the exterior sector to a sector in a ball and
preserves the direction of every ray.
-/

namespace ZilberPink.Energy.Hermitian.EndAngle

open Set Metric

def piece (U : Set ℂ) (p : ℂ) (K : Set ℂ) : Set ℂ := {z ∈ U | z - p ∈ K}

variable {U K : Set ℂ} {p : ℂ} {R : ℝ}

theorem isOpen_piece (h : IsOpen U) (hk : IsOpen K) : IsOpen (piece U p K) :=
  h.inter (hk.preimage (continuous_id.sub continuous_const))

theorem Radial.ne {z : ℂ} (h : Radial K) (hz : z ∈ K) : z ≠ 0 := fun he => h.nonzero (he ▸ hz)

theorem Radial.simple_ball (h : Radial K) (hr : 0 < R) :
    IsSimplyConnected (ball 0 R ∩ K) := by
  obtain ⟨w,hw,hn,hs⟩ := h.center _ hr
  have hb : w ∈ ball 0 R := mem_ball_zero_iff.mpr hn
  haveI : ContractibleSpace ↥(ball 0 R ∩ K) :=
    (((convex_ball _ _).starConvex hb).inter hs).contractibleSpace ⟨w,hb,hw⟩
  exact inferInstanceAs (SimplyConnectedSpace ↥(ball 0 R ∩ K))

theorem Radial.simple_finite (h : Radial K) (hr : 0 < R) :
    IsSimplyConnected (piece (finiteEnd p R) p K) := by
  let e := Homeomorph.addRight (-p)
  have he : piece (finiteEnd p R) p K = e ⁻¹' (ball 0 R ∩ K) := by
    ext z
    change ((0 < ‖z-p‖ ∧ ‖z-p‖ < R) ∧ z-p ∈ K) ↔ z + -p ∈ ball 0 R ∧ z + -p ∈ K
    rw [← sub_eq_add_neg,mem_ball_zero_iff]
    exact ⟨fun hz => ⟨hz.1.2,hz.2⟩,fun hz => ⟨⟨norm_pos_iff.mpr (h.ne hz.2),hz.1⟩,hz.2⟩⟩
  rw [he,e.isSimplyConnected_preimage]
  exact h.simple_ball hr

noncomputable def invert (z : ℂ) := (‖z‖⁻¹ ^ 2) • z

theorem invert_norm {z : ℂ} (hz : z ≠ 0) : ‖invert z‖ = ‖z‖⁻¹ := by
  rw [invert,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),pow_two,mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz),mul_one]

theorem invert_invert {z : ℂ} (hz : z ≠ 0) : invert (invert z) = z := by
  rw [invert,invert_norm hz,inv_inv,invert,smul_smul,← mul_pow,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_pow,one_smul]

theorem continuousAt_invert {z : ℂ} (hz : z ≠ 0) : ContinuousAt invert z :=
  ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hz)).pow 2).smul continuousAt_id

theorem Radial.invert_mem (h : Radial K) {z : ℂ} (hz : z ∈ K) : invert z ∈ K :=
  (h.smul _ (pow_pos (inv_pos.mpr (norm_pos_iff.mpr (h.ne hz))) _) z).mpr hz

theorem Radial.outer_mem (h : Radial K) (hr : 0 < R) {z : ℂ} (hz : z ∈ infinityEnd R ∩ K) :
    invert z ∈ ball 0 R⁻¹ ∩ K := by
  rw [mem_inter_iff,mem_ball_zero_iff,invert_norm (h.ne hz.2)]
  exact ⟨(inv_lt_inv₀ (hr.trans hz.1) hr).mpr hz.1,h.invert_mem hz.2⟩

theorem Radial.inner_mem (h : Radial K) (hr : 0 < R) {z : ℂ} (hz : z ∈ ball 0 R⁻¹ ∩ K) :
    invert z ∈ infinityEnd R ∩ K := by
  refine ⟨?_,h.invert_mem hz.2⟩
  change R < ‖invert z‖
  rw [invert_norm (h.ne hz.2)]
  exact (lt_inv_comm₀ hr (norm_pos_iff.mpr (h.ne hz.2))).mpr (mem_ball_zero_iff.mp hz.1)

theorem Radial.continuous_invert (h : Radial K) (A : Set ℂ) :
    Continuous (fun z : ↥(A ∩ K) => invert z.val) :=
  continuous_iff_continuousAt.mpr fun z =>
    (continuousAt_invert (h.ne z.property.2)).comp continuous_subtype_val.continuousAt

noncomputable def Radial.outerHomeomorph (h : Radial K) (hr : 0 < R) :
    ↥(infinityEnd R ∩ K) ≃ₜ ↥(ball 0 R⁻¹ ∩ K) where
  toFun z := ⟨invert z.val,h.outer_mem hr z.property⟩
  invFun z := ⟨invert z.val,h.inner_mem hr z.property⟩
  left_inv z := Subtype.ext (invert_invert (h.ne z.property.2))
  right_inv z := Subtype.ext (invert_invert (h.ne z.property.2))
  continuous_toFun := (h.continuous_invert _).subtype_mk _
  continuous_invFun := (h.continuous_invert _).subtype_mk _

theorem Radial.simple_infinity (h : Radial K) (hr : 0 < R) :
    IsSimplyConnected (piece (infinityEnd R) 0 K) := by
  have he : piece (infinityEnd R) 0 K = infinityEnd R ∩ K := by ext; simp [piece]
  rw [he]
  exact (h.outerHomeomorph hr).toHomotopyEquiv.simplyConnectedSpace_iff.mpr (h.simple_ball (inv_pos.mpr hr))

end ZilberPink.Energy.Hermitian.EndAngle
