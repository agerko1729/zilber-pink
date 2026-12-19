import ZilberPink.PowerTraceNilpotent
import ZilberPink.TannakianTrace
import Mathlib.Algebra.Polynomial.Expand

/-!
# A common annihilator from a finite-dimensional span of traces of one fixed power
-/

namespace ZilberPink.Tannakian

open Arithmetic Polynomial Set
noncomputable section

variable {G K B : Type} [Group G] [Field K] {r : ℕ}

def powerTrace (m : ℕ) (ρ : G →* Square K r) (x : G) : K := (ρ (x^m)).trace

theorem power_trace_test (m : ℕ) (x : G) (p : Polynomial K) :
    ∃ L : (G → K) →ₗ[K] K, ∀ ρ : G →* Square K r,
      L (powerTrace m ρ) = (aeval (ρ x ^ m) p).trace := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨L,hL⟩ := hp
    obtain ⟨U,hU⟩ := hq
    exact ⟨L+U,fun ρ => by rw [LinearMap.add_apply,hL,hU,map_add,Matrix.trace_add]⟩
  | monomial n c =>
    refine ⟨c • LinearMap.proj (x^n),fun ρ => ?_⟩
    change c • (ρ ((x^n)^m)).trace = _
    rw [aeval_monomial,← Algebra.smul_def,Matrix.trace_smul,map_pow,map_pow,← pow_mul,← pow_mul,
      Nat.mul_comm n]

variable [CharZero K] (ρ : B → G →* Square K r) {m : ℕ} (hm : 0 < m)
    (hf : (Submodule.span K (range fun b => powerTrace m (ρ b))).FG)

include hm hf

theorem power_annihilator (x : G) : ∃ q : Polynomial K, q ≠ 0 ∧ ∀ b, aeval (ρ b x) q = 0 := by
  classical
  obtain ⟨S,hS⟩ := finite_generators _ hf
  let q := ∏ i ∈ S, (ρ i x ^ m).charpoly
  have hn : q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (ρ i x ^ m).charpoly_monic.ne_zero)
  have hq (i : B) (hi : i ∈ S) : aeval (ρ i x ^ m) q = 0 := by
    obtain ⟨u,hu⟩ := Finset.dvd_prod_of_mem (fun j => (ρ j x ^ m).charpoly) hi
    rw [show q = _ from hu,map_mul,Matrix.aeval_self_charpoly,zero_mul]
  refine ⟨expand K m (q^r),(expand_ne_zero hm).mpr (pow_ne_zero r hn),fun b => ?_⟩
  rw [expand_eq_comp_X_pow,aeval_comp,map_pow,map_pow,aeval_X]
  refine pow_eq_zero_of_power_traces _ fun k hk => ?_
  obtain ⟨L,hL⟩ := power_trace_test (r := r) m x (q^k)
  rw [← map_pow,← hL]
  have ht : Submodule.span K ((fun j => powerTrace m (ρ j)) '' (S : Set B)) ≤ L.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,hj,rfl⟩
    change L (powerTrace m (ρ j)) = 0
    rw [hL,map_pow,hq j hj,zero_pow hk.ne',Matrix.trace_zero]
  exact ht (hS b)

theorem finite_values_of_power (x : G) : (range fun b => matrixTrace (ρ b) x).Finite := by
  obtain ⟨p,hp,he⟩ := power_annihilator ρ hm hf x
  obtain ⟨T,hT,f,hf'⟩ := Scott.finite_similarity (fun b => ρ b x) p hp he
  haveI := hT
  choose a ha using fun j : range f => j.property
  refine (finite_range (fun j => (ρ (a j) x).trace)).subset ?_
  rintro _ ⟨b,rfl⟩
  let j : range f := ⟨f b,mem_range_self b⟩
  obtain ⟨Q,hQ,hQ'⟩ := hf' (a j) b (ha j)
  exact ⟨j,Scott.trace_eq_of_similar hQ hQ'⟩

end
end ZilberPink.Tannakian
