import ZilberPink.CycloPrimitive
import Mathlib.RingTheory.Trace.Basic

/-!
# Recovering one element from integral relative traces

The auxiliary field can intersect the cyclotomic
field. Projecting onto the original embedding
avoids a linear disjointness assumption.
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

variable {E K : IntermediateField ℚ ℂ} [NumberField E] [NumberField K] (P : Primitive E)

abbrev Primitive.extend (P : Primitive E) (K : IntermediateField ℚ ℂ) :=
  IntermediateField.adjoin K {(P.a:ℂ)}

theorem Primitive.moments {q : Polynomial E} (hq : ∀ σ : ℂ ≃+* ℂ,
    q.eval₂ (algebraMap E ℂ) (σ (P.a:ℂ)) = if σ (P.a:ℂ) = P.a then 1 else 0)
    {x : ℂ} (hx : x ∈ P.extend K) (hi : IsIntegral ℤ x) {M A : ℝ} (hA : 1 ≤ A)
    (ha : ∀ σ : ℂ ≃+* ℂ, ‖σ (P.a:ℂ)‖ ≤ A) (hM : ∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ M) :
    ∃ y : Fin (q.natDegree+1) → ℂ,
      (∑ j : Fin (q.natDegree+1), (q.coeff j:ℂ)*y j) = x ∧ ∀ j, y j ∈ K ∧ IsIntegral ℤ (y j) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (y j)‖ ≤ Module.finrank ℚ E * A^q.natDegree * M := by
  classical
  let F := P.extend K
  let a : F := IntermediateField.AdjoinSimple.gen K (P.a:ℂ)
  let v : F := ⟨x,hx⟩
  have ha' : IsIntegral K (P.a:ℂ) := P.integral.tower_top
  letI : FiniteDimensional K F := IntermediateField.adjoin.finiteDimensional ha'
  letI : NumberField F := NumberField.of_module_finite K F
  let B := F →ₐ[K] ℂ
  choose τ hτ using fun σ : B => Precision.LineApprox.aut_embeddings (algebraMap F ℂ) σ.toRingHom
  have hτ' (σ : B) (u : F) : τ σ (u:ℂ) = σ u := hτ σ u
  have hsep {σ ρ : B} (h : σ a = ρ a) : σ = ρ := by
    apply (IntermediateField.adjoin.powerBasis ha').algHom_ext
    rwa [IntermediateField.adjoin.powerBasis_gen]
  let i : B := F.val
  let g : B → E →+* ℂ := fun σ => (τ σ).toRingHom.comp (algebraMap E ℂ)
  have hg : Function.Injective g := by
    intro σ ρ h
    apply hsep
    rw [← hτ' σ,← hτ' ρ]
    exact DFunLike.congr_fun h P.a
  have hd : Fintype.card B ≤ Module.finrank ℚ E := by
    rw [← NumberField.Embeddings.card E ℂ]
    exact Fintype.card_le_of_injective g hg
  let y := fun j : Fin (q.natDegree+1) => ∑ σ : B, σ (a^(j:ℕ)*v)
  refine ⟨y,?_,fun j => ?_⟩
  · have he (σ : B) : (∑ j : Fin (q.natDegree+1), (q.coeff j:ℂ)*σ (a^(j:ℕ)*v)) =
        if σ = i then x else 0 := by
      simp only [map_mul,map_pow,← mul_assoc,← Finset.sum_mul]
      have hs : q.eval₂ (algebraMap E ℂ) (σ a) = ∑ j : Fin (q.natDegree+1), (q.coeff j:ℂ)*(σ a)^(j:ℕ) := by
        rw [eval₂_eq_sum_range,← Fin.sum_univ_eq_sum_range]
        rfl
      rw [← hs,show σ a = τ σ (P.a:ℂ) from (hτ' σ a).symm,hq]
      by_cases h : σ = i
      · have hh : τ σ (P.a:ℂ) = P.a := (hτ' σ a).trans (by rw [h]; rfl)
        rw [if_pos hh,one_mul,if_pos h,h]
        rfl
      have hh : τ σ (P.a:ℂ) ≠ P.a := fun hh => h (hsep ((hτ' σ a).symm.trans hh))
      rw [if_neg hh,zero_mul,if_neg h]
    unfold y
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [he]
    simp
  have he : y j = algebraMap K ℂ (Algebra.trace K F (a^(j:ℕ)*v)) := (trace_eq_sum_embeddings ℂ).symm
  have hi' : IsIntegral ℤ v := (isIntegral_algebraMap_iff (algebraMap F ℂ).injective).mp hi
  have ha' : IsIntegral ℤ a := (isIntegral_algebraMap_iff (algebraMap F ℂ).injective).mp P.integral
  refine ⟨he.symm ▸ (Algebra.trace K F (a^(j:ℕ)*v)).property,?_,fun ρ => ?_⟩
  · exact IsIntegral.sum _ (fun σ _ => ((ha'.pow _).mul hi').map σ)
  have hM' : 0 ≤ M := (norm_nonneg _).trans (hM ρ)
  have hnorm (σ : B) : ‖ρ (σ (a^(j:ℕ)*v))‖ ≤ A^q.natDegree*M := by
    rw [map_mul,map_pow,← hτ' σ a,← hτ' σ v,map_mul,map_pow,norm_mul,norm_pow]
    refine mul_le_mul ?_ (hM ((τ σ).trans ρ)) (by positivity) (by positivity)
    exact (pow_le_pow_left₀ (norm_nonneg _) (ha ((τ σ).trans ρ)) _).trans
      (pow_le_pow_right₀ hA (Nat.le_of_lt_succ j.isLt))
  unfold y
  rw [map_sum]
  calc
    _ ≤ ∑ σ : B, ‖ρ (σ (a^(j:ℕ)*v))‖ := norm_sum_le _ _
    _ ≤ ∑ _ : B, A^q.natDegree*M := Finset.sum_le_sum fun σ _ => hnorm σ
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity)

end
end ZilberPink.CycloSpecialization
