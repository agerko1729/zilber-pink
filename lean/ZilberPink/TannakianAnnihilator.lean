import ZilberPink.ScottSimilarity
import ZilberPink.ATMatrixSpan
import ZilberPink.AOStabilizer
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# A characteristic polynomial test transfers along linear relations between characters
-/

namespace ZilberPink.Tannakian

open Arithmetic Polynomial Set
noncomputable section

variable {G K B : Type} [Group G] [Field K] {r : ℕ}

theorem trace_test (x y : G) (p : Polynomial K) :
    ∃ L : (G → K) →ₗ[K] K, ∀ ρ : G →* Square K r,
      L (matrixTrace ρ) = (aeval (ρ x) p * ρ y).trace := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨L,hL⟩ := hp
    obtain ⟨U,hU⟩ := hq
    exact ⟨L+U,fun ρ => by rw [LinearMap.add_apply,hL,hU,map_add,add_mul,Matrix.trace_add]⟩
  | monomial n c =>
    refine ⟨c • LinearMap.proj (x^n*y),fun ρ => ?_⟩
    change c • (ρ (x^n*y)).trace = _
    rw [aeval_monomial,← Algebra.smul_def,smul_mul_assoc,Matrix.trace_smul,map_mul,map_pow]

theorem polynomial_mem (ρ : G →* Square K r) (x : G) (p : Polynomial K) :
    aeval (ρ x) p ∈ Submodule.span K (range ρ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | monomial n c =>
    rw [aeval_monomial,← Algebra.smul_def,← map_pow]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _))

theorem common_annihilator (ρ : B → G →* Square K r) (hρ : ∀ b, TraceSeparates (ρ b))
    (S : Finset B) (hS : ∀ b, matrixTrace (ρ b) ∈
      Submodule.span K ((fun b => matrixTrace (ρ b)) '' (S : Set B))) (x : G) :
    ∃ q : Polynomial K, q ≠ 0 ∧ ∀ b, aeval (ρ b x) q = 0 := by
  classical
  let q := ∏ i ∈ S, (ρ i x).charpoly
  have hq (i : B) (hi : i ∈ S) : aeval (ρ i x) q = 0 := by
    obtain ⟨u,hu⟩ := Finset.dvd_prod_of_mem (fun j => (ρ j x).charpoly) hi
    rw [show q = _ from hu,map_mul,Matrix.aeval_self_charpoly,zero_mul]
  refine ⟨q,Finset.prod_ne_zero_iff.mpr (fun i _ => (ρ i x).charpoly_monic.ne_zero),fun b => ?_⟩
  refine hρ b _ (polynomial_mem _ x q) fun y => ?_
  obtain ⟨L,hL⟩ := trace_test (r := r) x y q
  rw [← hL]
  have ht : Submodule.span K ((fun j => matrixTrace (ρ j)) '' (S : Set B)) ≤ L.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,hj,rfl⟩
    change L (matrixTrace (ρ j)) = 0
    rw [hL,hq j hj,zero_mul,Matrix.trace_zero]
  exact ht (hS b)

end
end ZilberPink.Tannakian
