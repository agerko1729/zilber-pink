import ZilberPink.ASGeneric
import ZilberPink.MRConjugation
import ZilberPink.ARPrimeTarget

/-! # Multiplicativity of a loop comparison on the loop span -/

namespace ZilberPink.Coordinates

open Set
open scoped Matrix.Norms.Elementwise

variable {r s : ℕ}

private theorem frameRegular_linear (F : Mat r →ₗ[ℂ] Mat s) (i j : Fin s) :
    FrameRegular (fun A => F A i j) := by
  have he (A : Mat r) : F A i j = ∑ u, ∑ v, A u v * F (Matrix.single u v 1) i j := by
    have hh : A = ∑ u, ∑ v, A u v • (Matrix.single u v 1 : Mat r) := by
      simp only [Matrix.smul_single,smul_eq_mul,mul_one]
      exact Matrix.matrix_eq_sum_single A
    conv_lhs => rw [hh]
    simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [show (fun A => F A i j) = _ from funext he]
  exact FrameRegular.sum Finset.univ fun _ => FrameRegular.sum Finset.univ fun _ =>
    (FrameRegular.entry _ _).mul (FrameRegular.const _)

namespace Variation.LoopMap

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s} {z : X} {F : Mat r →ₗ[ℂ] Mat s} (h : V.LoopMap W z F)

include h

theorem mul_span {A B : Mat r} (ha : A ∈ V.loopSpan z) (hb : B ∈ V.loopSpan z) :
    F (A * B) = F A * F B := by
  induction ha using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨_,⟨γ,rfl⟩,rfl⟩ := hT
    induction hb using Submodule.span_induction with
    | mem S hS =>
      obtain ⟨_,⟨δ,rfl⟩,rfl⟩ := hS
      have he := h (δ.trans γ)
      rw [transportChange_trans_mul,transportChange_trans_mul,RationalChange.mul_l,RationalChange.mul_l] at he
      rw [h γ,h δ,he]
    | zero => simp
    | add _ _ _ _ hx hy => rw [mul_add,map_add,map_add,mul_add,hx,hy]
    | smul _ _ _ hx => rw [Matrix.mul_smul,map_smul,map_smul,Matrix.mul_smul,hx]
  | zero => simp
  | add _ _ _ _ hx hy => rw [add_mul,map_add,map_add,add_mul,hx,hy]
  | smul _ _ _ hx => rw [Matrix.smul_mul,map_smul,map_smul,Matrix.smul_mul,hx]

theorem regularHom : RegularHom (V.algebraicMonodromy z) F where
  regular := frameRegular_linear F
  one := by simpa only [transportChange_refl_l] using h (.refl _)
  mul _ ha _ hb := h.mul_span (V.algebraicMonodromy_le_loopSpan z ha) (V.algebraicMonodromy_le_loopSpan z hb)
  map σ _ ha := (h.rational σ (V.algebraicMonodromy_le_loopSpan z ha)).2

theorem maps_algebraicMonodromy : MapsTo F (V.algebraicMonodromy z) (W.algebraicMonodromy z) := by
  apply (W.rational_algebraicMonodromy z).mapsTo_frameClosure h.regularHom.regular
  · rintro _ ⟨e,_,rfl⟩
    exact e.det_left_ne_zero
  · exact fun _ ha => h.regularHom.det_ne (V.rational_algebraicMonodromy z) ha
  · rintro _ ⟨_,⟨γ,rfl⟩,rfl⟩
    rw [h γ]
    exact mem_matrixClosure _ ⟨γ,rfl⟩

end Variation.LoopMap
end ZilberPink.Coordinates
