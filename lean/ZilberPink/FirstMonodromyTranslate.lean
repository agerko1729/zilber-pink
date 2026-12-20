import ZilberPink.InfinitesimalFramed

/-! Returning to the original affine coordinate after moving the mark. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open Coordinates Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {A B C : ℂ → Mat r} {P P' : Finset ℂ} {x b t : ℂ} {E : Mat r}

theorem framed_translate (hp : ∀ z, z ∉ P' ↔ z+t ∉ P) :
    Framed P' (fun z => A (z+t)) (fun z => B (z+t)) x E ↔ Framed P A B (x+t) E := by
  constructor
  · rintro ⟨F,hF,h₀⟩
    refine ⟨fun z => F (z-t),fun z hz => ?_,by simpa using h₀⟩
    have h := hF (z-t) ((hp _).mpr (by simpa using hz))
    have hk := h.scomp_of_eq z ((hasDerivAt_id' z).sub_const t) rfl
    simpa only [SolvesAt,Function.comp_def,sub_add_cancel,one_smul] using hk
  rintro ⟨F,hF,h₀⟩
  refine ⟨fun z => F (z+t),fun z hz => ?_,h₀⟩
  have hk := (hF (z+t) ((hp z).mp hz)).scomp_of_eq z ((hasDerivAt_id' z).add_const t) rfl
  simpa only [SolvesAt,Function.comp_def,one_smul] using hk

private theorem adjust_velocity (U V W T : Mat r) (c : ℂ) :
    (U * V - V * U + (W + c • T)) - c • T = U * (V - c • U) - (V - c • U) * U + W := by
  simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc]
  abel

theorem framed_velocity (hd : ∀ z ∉ P, DifferentiableAt ℂ A z)
    (h : ∀ z ∉ P, C z = B z + b • deriv A z) :
    Framed P A C x E ↔ Framed P A B x (E - b • A x) := by
  constructor
  · rintro ⟨F,hF,h₀⟩
    refine ⟨fun z => F z - b • A z,fun z hz => ?_,by simp [h₀]⟩
    apply ((hF z hz).sub ((hd z hz).hasDerivAt.const_smul b)).congr_deriv
    rw [h z hz]
    exact adjust_velocity (A z) (F z) (B z) (deriv A z) b
  rintro ⟨F,hF,h₀⟩
  refine ⟨fun z => F z + b • A z,fun z hz => ?_,by simp [h₀]⟩
  apply ((hF z hz).add ((hd z hz).hasDerivAt.const_smul b)).congr_deriv
  simp only [h z hz,mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
  abel

end
end ZilberPink.Fuchsian.Infinitesimal
