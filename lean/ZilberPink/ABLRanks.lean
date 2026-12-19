import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import ZilberPink.ABLPolynomials
import Mathlib.RingTheory.Localization.Module
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Ranks of integral functions after extending coefficients

The evaluation set can be infinite. Only the module spanned
by the integral functions needs to be finite.
-/

namespace ZilberPink.RationalLocus

open Set Module Submodule
noncomputable section

variable {I J L : Type} (R K : Type) [CommRing R] [Field K] [CharZero K]

def liftValues : (J → ℤ) →ₗ[ℤ] (J → R) :=
  (AddMonoidHom.mk' (fun v : J → ℤ => fun j => (v j : R)) (fun _ _ => funext fun _ => Int.cast_add ..)).toIntLinearMap

private theorem field_independent [Fintype I] (v : I → J → ℤ) (h : LinearIndependent ℤ v) :
    LinearIndependent K (liftValues K ∘ v) := by
  have hi : Function.Injective (liftValues (J := J) ℚ) :=
    fun _ _ he => funext fun j => Int.cast_injective (congrFun he j)
  have hq := (LinearIndependent.iff_fractionRing ℤ ℚ).mp (h.map' _ (LinearMap.ker_eq_bot.mpr hi))
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro F
  apply Fintype.linearIndependent_iff.mp hq (F ∘ a) _ i
  funext j
  have he := congrFun ha j
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,Function.comp_apply] at he ⊢
  change ∑ i, a i * (v i j : K) = 0 at he
  change ∑ i, F (a i) * (v i j : ℚ) = 0
  have hh (x : K) (n : ℤ) : F (x * n) = F x * n := by
    simpa only [zsmul_eq_mul,mul_comm] using map_zsmul F n x
  simpa only [map_sum,hh,map_zero] using congrArg F he

private theorem ring_independent [Fintype I] (F : R →+* K) (hi : Function.Injective F)
    (v : I → J → ℤ) (h : LinearIndependent ℤ v) : LinearIndependent R (liftValues R ∘ v) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  apply (map_eq_zero_iff _ hi).mp
  apply Fintype.linearIndependent_iff.mp (field_independent K v h) (F ∘ a) _ i
  funext j
  have he := congrFun ha j
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,Function.comp_apply] at he ⊢
  change ∑ i, a i * (v i j : R) = 0 at he
  change ∑ i, F (a i) * (v i j : K) = 0
  simpa only [map_sum,map_mul,map_intCast,map_zero] using congrArg F he

private theorem span_le_cast (v : I → J → ℤ) (w : L → J → ℤ) (h : span ℤ (range v) ≤ span ℤ (range w)) :
    span R (range (liftValues R ∘ v)) ≤ span R (range (liftValues R ∘ w)) := by
  let W := span R (range (liftValues R ∘ w))
  have hw : span ℤ (range w) ≤ (W.restrictScalars ℤ).comap (liftValues R) := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact subset_span (mem_range_self j)
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact hw (h (subset_span (mem_range_self i)))

theorem finrank_liftValues [Nontrivial R] (F : R →+* K) (hi : Function.Injective F)
    (v : I → J → ℤ) [Module.Finite ℤ (span ℤ (range v))] :
    finrank R (span R (range (liftValues R ∘ v))) = finrank ℤ (span ℤ (range v)) := by
  let E := span ℤ (range v)
  letI : Module.Free ℤ E := Module.free_of_finite_type_torsion_free'
  let b := finBasis ℤ E
  let w := E.subtype ∘ b
  have hw : span ℤ (range w) = E := by
    rw [show w = E.subtype ∘ b from rfl,range_comp,span_image,b.span_eq,map_subtype_top]
  have he := le_antisymm (span_le_cast R v w hw.ge) (span_le_cast R w v hw.le)
  rw [he,finrank_span_eq_card (ring_independent R K F hi w (b.linearIndependent.map' _ E.ker_subtype)),
    Fintype.card_fin]

end
end ZilberPink.RationalLocus
