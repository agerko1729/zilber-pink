import ZilberPink.KummerConjugates
import Mathlib.FieldTheory.PrimitiveElement

/-!
# An integral primitive element and a projector onto one embedding
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

variable (E : IntermediateField ℚ ℂ) [NumberField E]

structure Primitive where
  a : E
  integral : IsIntegral ℤ (a:ℂ)
  generate : IntermediateField.adjoin ℚ {(a:ℂ)} = E

theorem exists_primitive : Nonempty (Primitive E) := by
  obtain ⟨z,hz⟩ := Field.exists_primitive_element ℚ E
  have h : IsAlgebraic ℤ z := (IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr (IsIntegral.of_finite ℚ z).isAlgebraic
  obtain ⟨b,hb,hi⟩ := h.exists_integral_multiple
  let a := b • z
  let J := IntermediateField.adjoin ℚ {(a:ℂ)}
  refine ⟨⟨a,hi.algebraMap,le_antisymm (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr a.property)) ?_⟩⟩
  have hv : (z:ℂ) ∈ J := by
    have hh : (a:ℂ) ∈ J := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
    have he : (a:ℂ) = (b:ℂ)*(z:ℂ) := by simp [a,zsmul_eq_mul]
    rw [he] at hh
    simpa [Int.cast_ne_zero.mpr hb] using J.div_mem hh (J.intCast_mem b)
  have H : (⊤ : IntermediateField ℚ E) ≤ J.comap E.val := by
    rw [← hz]
    exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hv)
  intro y hy
  exact H (show (⟨y,hy⟩:E) ∈ ⊤ by trivial)

variable {E}

theorem Primitive.projector (P : Primitive E) :
    ∃ q : Polynomial E, ∀ σ : ℂ ≃+* ℂ,
      q.eval₂ (algebraMap E ℂ) (σ (P.a:ℂ)) = if σ (P.a:ℂ) = P.a then 1 else 0 := by
  classical
  let f := minpoly ℚ P.a
  let p := f.map (algebraMap ℚ E)
  have hf : p.Separable := (minpoly.irreducible (IsIntegral.of_finite ℚ P.a)).separable.map
  have he : p.eval P.a = 0 := by rw [eval_map]; exact minpoly.aeval _ _
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr he
  have hq' : q.eval P.a ≠ 0 := by
    intro hh
    obtain ⟨u,v,h⟩ := hf
    have hg := congrArg (fun g : Polynomial E => g.eval P.a) h
    simp [hq,derivative_mul,hh] at hg
  refine ⟨C (q.eval P.a)⁻¹*q,fun σ => ?_⟩
  split_ifs with h
  · rw [h,show (P.a:ℂ) = algebraMap E ℂ P.a from rfl,eval₂_at_apply,eval_mul,eval_C,inv_mul_cancel₀ hq',map_one]
  have hv : p.eval₂ (algebraMap E ℂ) (σ (P.a:ℂ)) = 0 := by
    let τ := σ.toRingHom.comp (algebraMap E ℂ)
    have hh : p.eval₂ τ (τ P.a) = 0 := by rw [eval₂_at_apply,he,map_zero]
    change p.eval₂ (algebraMap E ℂ) (τ P.a) = 0
    unfold p at hh ⊢
    rw [eval₂_map,Subsingleton.elim ((algebraMap E ℂ).comp (algebraMap ℚ E)) (τ.comp (algebraMap ℚ E))]
    rwa [eval₂_map] at hh
  rw [hq,eval₂_mul,eval₂_sub,eval₂_X,eval₂_C,mul_eq_zero] at hv
  rw [eval₂_mul,hv.resolve_left (sub_ne_zero.mpr h),mul_zero]

end
end ZilberPink.CycloSpecialization
