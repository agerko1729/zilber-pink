import ZilberPink.DiskMeasureCompact

/-!
# Positivity for bounded continuous tests on the affine space
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

namespace MeasureConstruction

variable {n : ℕ} {f g : Vec n → ℝ} {d e : ℝ}

open MeasureTheory RealRMK CompactlySupported Set Filter
variable {M ρ : ℝ}

theorem Cone.mono (h : Cone d f) (hg : ∀ z, f z ≤ g z) : Cone d g :=
  ⟨h.1,fun ε he => (h.2 ε he).mono le_rfl fun z => add_le_add_left (hg z) ε⟩

private def truncate (x : C_c(Vec n,ℝ)) (hg : Continuous g) (C : ℝ) : C_c(Vec n,ℝ) :=
  ⟨⟨fun z => x z * (g z-C),(map_continuous x).mul (hg.sub continuous_const)⟩,x.hasCompactSupport.mul_right⟩

theorem Supported.integral {Λ : C_c(Vec n,ℝ) →ₚ[ℝ] ℝ} (h : Supported Λ f M ρ)
    (hM : 0 ≤ M) (hg : Continuous g) {C a b : ℝ} (hC : ∀ z, |g z| ≤ C)
    (hc : Cone d (fun z => a+b*f z+g z)) :
    0 ≤ d*M+a+b*ρ + ∫ z, g z ∂(rieszMeasure Λ) := by
  let μ := rieszMeasure Λ
  have : IsProbabilityMeasure μ := h.probability hM
  have hC' : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hint : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all μ hC)
  have hi (B : ℝ) (hB : 0 < B) : 0 ≤ (d*M+a+b*ρ + ∫ z, g z ∂μ)*B + 2*C*M := by
    obtain ⟨x,hx,hL⟩ := h.plateau B hB
    let y := truncate x hg C
    have hy (z : Vec n) : g z ≤ C + y z ∧ C + y z ≤ g z + 2*C - 2*C*x z := by
      change g z ≤ C + x z*(g z-C) ∧ C + x z*(g z-C) ≤ _
      have h' := sub_nonneg.mpr (hx z).2
      obtain ⟨h₁,h₂⟩ := abs_le.mp (hC z)
      constructor
      · linarith only [mul_nonneg h' (sub_nonneg.mpr h₂)]
      linarith only [mul_nonneg h' (show 0 ≤ g z+C by linarith)]
    have he := h d (a+C) b y (hc.mono (fun z => by linarith [(hy z).1]))
    have hx' := (map_continuous x).integrable_of_hasCompactSupport (μ:=μ) x.hasCompactSupport
    have hy' := (map_continuous y).integrable_of_hasCompactSupport (μ:=μ) y.hasCompactSupport
    have ht : (∫ z, C + y z ∂μ) ≤ ∫ z, g z + 2*C - 2*C*x z ∂μ :=
      integral_mono ((integrable_const C).add hy') ((hint.add (integrable_const _)).sub (hx'.const_mul _))
        (fun z => (hy z).2)
    have hint' : Integrable (fun z => g z+2*C) μ := hint.add (integrable_const _)
    rw [integral_add (integrable_const _) hy',integral_sub hint' (hx'.const_mul (2*C)),
      integral_add hint (integrable_const _),integral_const_mul (2*C)] at ht
    simp only [integral_const,probReal_univ,one_smul] at ht
    change C + (∫ z, y z ∂(rieszMeasure Λ)) ≤ (∫ z, g z ∂μ) + 2*C - 2*C*(∫ z, x z ∂(rieszMeasure Λ)) at ht
    rw [integral_rieszMeasure,integral_rieszMeasure] at ht
    linarith only [mul_nonneg he hB.le,mul_le_mul_of_nonneg_right ht hB.le,mul_le_mul_of_nonneg_left hL hC']
  by_contra! hn
  let D := -(d*M+a+b*ρ + ∫ z, g z ∂μ)
  have hp : 0 < D := neg_pos.mpr hn
  let B := (2*C*M+1)/D
  have hb : 0 < B := by positivity
  have he : B*D = 2*C*M+1 := div_mul_cancel₀ _ hp.ne'
  unfold D at he
  linarith only [he,hi B hb]

def Respects (μ : Measure (Vec n)) (M : ℝ) : Prop :=
  ∀ (p : ZPoly n), p ≠ 0 → ∀ (m : ℕ), p.totalDegree ≤ m →
    ∀ g : Vec n → ℝ, Continuous g → (∃ C, ∀ z, |g z| ≤ C) →
      (∀ z, ‖MvPolynomial.eval z (cast n p)‖ ≤ Real.exp (m*(fs z/2)+g z)) →
      0 ≤ m*M + ∫ z, g z ∂μ

theorem exists_measure (hf : ∀ z, f z ∈ Icc 0 1) (hcf : Continuous f) (h : Positive f M ρ) :
    ∃ μ : Measure (Vec n), IsProbabilityMeasure μ ∧ (∫ z, f z ∂μ) = ρ ∧ Respects μ M := by
  obtain ⟨Λ,hΛ⟩ := exists_supported hf h
  refine ⟨rieszMeasure Λ,hΛ.probability h.1,?_,?_⟩
  · have h₁ (z) : |f z| ≤ 1 := by rw [abs_of_nonneg (hf z).1]; exact (hf z).2
    have h₂ := hΛ.integral h.1 hcf h₁ (d:=0) (a:=0) (b:= -1) (cone_nonneg le_rfl (by simp))
    have h₃ := hΛ.integral h.1 hcf.neg (C:=1) (fun z => by simpa using h₁ z)
      (d:=0) (a:=0) (b:=1) (cone_nonneg le_rfl (by simp))
    simp only [integral_neg] at h₃
    linarith
  rintro p hp m hm g hg ⟨C,hC⟩ hbound
  simpa using hΛ.integral h.1 hg hC (a:=0) (b:=0) (d:=m) (by simpa using cone_poly hp hm hbound)

end MeasureConstruction
end
end ZilberPink.Precision.DiskMoments
