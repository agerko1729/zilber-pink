import ZilberPink.DomainRegular

/-!
# Local holomorphic parameters before taking the quotient

A regular lowering slice supplies a holomorphic frame germ, a
left inverse in matrix coordinates and representatives of every
nearby flag. The parametrization precedes the stabilizer quotient.
-/

namespace ZilberPink.Coordinates.DomainQuotient

open Set Filter ComplexGerms
open scoped Topology Matrix.Norms.Elementwise

variable {r k : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {D : Set (polarizedFrames w a Q)}

def frames (D : Set (polarizedFrames w a Q)) : Set (Mat r) := Subtype.val '' D

def FlagInvariant (D : Set (polarizedFrames w a Q)) : Prop :=
  ∀ C ∈ frames D, ∀ B : Mat r, B.det ≠ 0 → (∀ p, step a B p = step a C p) → B ∈ frames D

/-- A chart of flags with holomorphic frame coordinates. -/
structure Parameter (C : D) (k : ℕ) where
  lift : Vec k → D
  param : Mat r → Vec k
  center : lift 0 = C
  analytic : AnalyticAt ℂ (fun t => (lift t).val.val) 0
  analyticParam : AnalyticAt ℂ param C.val.val
  inverse : ∀ᶠ t in 𝓝 0, param (lift t).val.val = t
  recovers : ∀ᶠ B in 𝓝 C, ∀ p, step a (lift (param B.val.val)).val.val p = step a B.val.val p
  unique : ∃ U ∈ 𝓝 (0 : Vec k), ∀ u ∈ U, ∀ v ∈ U,
    (∀ p, step a (lift u).val.val p = step a (lift v).val.val p) → u = v

theorem exists_parameter (C : D) (hf : FlagInvariant D)
    (hr : RegularAt (flagSlice a (frames D) C.val.val) 1 k) : Nonempty (Parameter C k) := by
  classical
  let B := C.val.val
  have hb : B.det ≠ 0 := C.val.property.1
  obtain ⟨ψ, q, hψ, hq, hc, hl, ht⟩ := hr
  let F : Vec k → Mat r := fun t => B * ψ t
  have hF : AnalyticAt ℂ F 0 :=
    ((LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ B)).analyticAt _).comp hψ
  have hf₀ : F 0 = B := by rw [show F 0 = B * ψ 0 from rfl, hc, mul_one]
  let L : Vec k → D := fun t =>
    if h : F t ∈ frames D then ⟨h.choose, h.choose_spec.1⟩ else C
  have he (t : Vec k) (h : ψ t ∈ flagSlice a (frames D) B) : (L t).val.val = F t := by
    have hv : F t ∈ frames D := h.2.2
    simp only [L, dif_pos hv]
    exact hv.choose_spec.2
  let R := LowerGauge.sliceCoordinates a B
  have hR : AnalyticAt ℂ R B := LowerGauge.analytic_sliceCoordinates a hb
  have h₀ : R B = 1 := LowerGauge.sliceCoordinates_self a hb
  have hrt : Tendsto R (𝓝 B) (𝓝 1) := h₀ ▸ hR.continuousAt.tendsto
  have hl₀ : L 0 = C := Subtype.ext (Subtype.ext ((he 0 hl.self_of_nhds.1).trans hf₀))
  refine ⟨⟨L, q ∘ R, hl₀, hF.congr (hl.mono fun t h => (he t h.1).symm),
    hq.comp_of_eq hR h₀, ?_, ?_, ?_⟩⟩
  · have hft : Tendsto F (𝓝 0) (𝓝 B) := hf₀ ▸ hF.continuousAt.tendsto
    filter_upwards [hl, hft.eventually (LowerGauge.eventually_sliceCoordinates a hb)] with t h hs
    have heq : R (F t) = ψ t :=
      LowerGauge.eq_of_lower_step_eq hb hs.1 h.1.1 hs.2.1 h.1.2.1 hs.2.2
    rw [Function.comp_apply, he t h.1, heq, h.2]
  · have hc' : Tendsto (fun A : D => A.val.val) (𝓝 C) (𝓝 B) :=
      (continuous_subtype_val.comp continuous_subtype_val).tendsto C
    filter_upwards [hc'.eventually (LowerGauge.eventually_sliceCoordinates a hb),
      (hrt.comp hc').eventually ht] with A h ha
    have hd : (B * R A.val.val).det ≠ 0 := by
      rw [Matrix.det_mul]
      exact mul_ne_zero hb h.1
    have hm : R A.val.val ∈ flagSlice a (frames D) B :=
      ⟨h.1, h.2.1, hf _ ⟨A.val, A.property, rfl⟩ _ hd h.2.2⟩
    have hψ' : ψ ((q ∘ R) A.val.val) = R A.val.val := ha hm
    rw [he _ (hψ'.symm ▸ hm), show F _ = B * ψ ((q ∘ R) A.val.val) from rfl, hψ']
    exact h.2.2
  · refine ⟨_, hl, ?_⟩
    intro u hu v hv h
    rw [he u hu.1, he v hv.1] at h
    have heq := LowerGauge.eq_of_lower_step_eq hb hu.1.1 hv.1.1 hu.1.2.1 hv.1.2.1 h
    exact hu.2.symm.trans ((congrArg q heq).trans hv.2)

end ZilberPink.Coordinates.DomainQuotient
