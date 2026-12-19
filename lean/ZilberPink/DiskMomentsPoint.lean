import ZilberPink.DiskMomentsRealization

/-!
# Marking the common algebraic point on a chosen sheet

All packet inequalities persist over any larger embedded number field.
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

open Separation
variable {d q : ℕ} {ι : Type*} {E : CoeffField} {T : ι → Set (Vec q)} {π : Fin d → Fin q}
    {U : Set (Vec d)} {b : ℕ}

structure Point (E : CoeffField) (q : ℕ) where
  field : CoeffField
  number : NumberField field
  level : E ≤ field
  coord : Fin q → field

attribute [instance] Point.number

namespace Point
variable (P : Point E q)

def val : Vec q := algebraMap P.field ℂ ∘ P.coord

def extend {F : CoeffField} (h : P.field ≤ F) : Fin q → F := IntermediateField.inclusion h ∘ P.coord

theorem extend_val {F : CoeffField} (h : P.field ≤ F) : algebraMap F ℂ ∘ P.extend h = P.val := rfl

def mass {F : CoeffField} (h : P.field ≤ F) (S : Set (Vec q)) : ℝ :=
  LineApprox.mass (packet (IntermediateField.inclusion (P.level.trans h)).toRingHom (P.extend h) S)

def heights (π : Fin d → Fin q) (N : ℕ) : Prop :=
  ∀ (F : CoeffField) [NumberField F] (h : P.field ≤ F) (i : Fin d), HeightLE (P.extend h (π i)) N

end Point

theorem Realizes.point (h : Realizes E T π U b) {C : Cutoff U} {M ρ δ : ℝ}
    (hc : Positive (sym C.f) M ρ) (hd : 0 < δ) (hb : δ < ρ/b) (i₀ : ι) :
    ∃ P : Point E q, P.val ∈ T i₀ ∧ P.val ∘ π ∈ U ∧ P.heights π ⌈2*(M+δ)⌉₊ ∧
      ∀ (F : CoeffField) [NumberField F] (hf : P.field ≤ F) (i : ι),
        ρ/b - δ ≤ P.mass hf {v ∈ T i | v ∘ π ∈ U} := by
  obtain ⟨K,hK,e,y,hh,hm⟩ := h C M ρ hc δ hd
  letI := hK
  obtain ⟨σ,hσ⟩ := exists_of_pos_avg ((sub_pos.mpr hb).trans_le (hm i₀))
  obtain ⟨⟨he,hs⟩,hu⟩ := mem_of_weight hσ
  let J := σ.toRatAlgHom.fieldRange
  let φ : K ≃ₐ[ℚ] J := AlgEquiv.ofInjective σ.toRatAlgHom σ.injective
  have : FiniteDimensional ℚ J := φ.toLinearEquiv.finiteDimensional
  have : NumberField J := NumberField.of_module_finite ℚ J
  have hJ : E ≤ J := by
    intro z hz
    have hz' : (φ (e ⟨z,hz⟩):ℂ) = z := DFunLike.congr_fun he (⟨z,hz⟩:E)
    exact hz' ▸ (φ (e ⟨z,hz⟩)).property
  let P : Point E q := ⟨J,inferInstance,hJ,φ ∘ y⟩
  refine ⟨P,hs,hu,?_,?_⟩
  · intro F hF hf i
    letI := hF
    exact height_map ((IntermediateField.inclusion hf).toRingHom.comp φ.toRingEquiv.toRingHom) (hh i)
  intro F hF hf i
  letI := hF
  let k := (IntermediateField.inclusion hf).toRingHom.comp φ.toRingEquiv.toRingHom
  have hk : k.comp e = (IntermediateField.inclusion (P.level.trans hf)).toRingHom := by
    apply RingHom.ext
    intro a
    exact Subtype.ext (DFunLike.congr_fun he a)
  have ht := (hm i).trans (weight_le_mass C π e y (T i) k)
  rw [hk] at ht
  exact ht

end
end ZilberPink.Precision.DiskMoments
