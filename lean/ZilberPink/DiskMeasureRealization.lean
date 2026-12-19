import ZilberPink.DiskMeasureWeights
import ZilberPink.DiskMomentsRealization

/-!
# Arithmetic approximation of the constructed measure
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

open Separation MeasureTheory MeasureConstruction Filter
variable {n : ℕ}

theorem Distribution.positive_moment (P : Distribution n) {U : Set (Vec n)} (C : Cutoff U) :
    Positive (sym C.f) P.cost (∫ z, C.f z ∂P.μ) := by
  have hb (z : Vec n) : ‖C.f z‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (C.bound z).1]; exact (C.bound z).2
  have hi : Integrable C.f P.μ := Integrable.of_bound C.f.continuous.aestronglyMeasurable 1 (ae_of_all _ hb)
  have hj : Integrable (fun z => C.f (star z)) P.μ :=
    Integrable.of_bound (C.f.continuous.comp continuous_star).aestronglyMeasurable 1 (ae_of_all _ fun z => hb (star z))
  have hs : Integrable (sym C.f) P.μ := (hi.add hj).div_const 2
  have he : (∫ z, sym C.f z ∂P.μ) = ∫ z, C.f z ∂P.μ := by
    unfold sym
    rw [integral_div,integral_add hi hj,← integral_map (μ:=P.μ) continuous_star.measurable.aemeasurable
      C.f.continuous.aestronglyMeasurable,P.conjugation]
    ring
  refine ⟨P.cost_nonneg,integral_nonneg (fun z => (C.bound z).1),?_,?_⟩
  · simpa using integral_mono hi (integrable_const 1) (fun z => (C.bound z).2)
  rintro v b ⟨m,p,hm,hp,hd,hp'⟩
  have h₁ : Integrable (fun z => fs z/2+b) P.μ := P.integrable.add (integrable_const _)
  have h₂ : Integrable (fun z => fs z/2+b-v*sym C.f z) P.μ := h₁.sub (hs.const_mul _)
  have ht : (∫ z, logNorm p z ∂P.μ) ≤ ∫ z, m*(fs z/2+b-v*sym C.f z) ∂P.μ := by
    refine integral_mono_ae (P.logs p hp) (h₂.const_mul _) ?_
    filter_upwards [P.generic p hp] with z hz
    exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr hz)).mpr (hp' z)
  rw [integral_const_mul,integral_sub h₁ (hs.const_mul _),integral_const_mul,he,
    integral_add P.integrable (integrable_const b),integral_const,probReal_univ,one_smul] at ht
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hm : (0:ℝ)<m)).mp
  unfold Distribution.cost
  linarith only [ht,P.positive p hp,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) P.nonneg]

variable {ι : Type*} {d q : ℕ}

def Approximates (E : CoeffField) (T : ι → Set (Vec q)) (π : Fin d → Fin q) (U : Set (Vec d)) (e : ℕ) : Prop :=
  ∀ (C : Cutoff U) (P : Distribution d) (δ : ℝ), 0 < δ →
    ∃ (K : CoeffField) (_ : NumberField K) (f : E →+* K) (y : Fin q → K),
      (∀ i : Fin d, LineApprox.absoluteHeight (y (π i)) ≤ P.cost+δ) ∧
      ∀ i, (∫ z, C.f z ∂P.μ)/e - δ ≤ avg (weight C π f y (T i))

theorem approximates_iff (E : CoeffField) (T : ι → Set (Vec q)) (π : Fin d → Fin q) (U : Set (Vec d)) (e : ℕ) :
    Approximates E T π U e ↔ Realizes E T π U e := by
  constructor
  · intro H C M ρ h δ hd
    obtain ⟨P,rfl,rfl⟩ := h.distribution
    exact H C P δ hd
  exact fun H C P δ hd => H C _ _ (P.positive_moment C) δ hd

end
end ZilberPink.Precision.DiskMoments
