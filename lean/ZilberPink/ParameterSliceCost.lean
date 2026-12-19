import ZilberPink.ParameterBranch
import ZilberPink.ParameterSlice
import ZilberPink.ZLClear

/-!
# Polynomial cost of specializing a low-height equation
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

namespace Slice

def cost (n k : ℕ) := k+k*k + (k^2*(k+1)^(n+1+1)+k*k) + (k^2+k*k+(k+1)^n)

variable {n k : ℕ} {x : Fin n → ℂ} {f : MvPolynomial (Fin (n+1+1)) ℂ}
    {L : CoeffField} [NumberField L] {N : ℕ}

theorem small (h : f ∈ Precision.tests (Fin (n+1+1)) k)
    (hr : Module.finrank ℚ L ≤ k) (hn : 0 < N) (ht : N ≤ 2^k) (hx : ∀ i, Clear L N k (x i)) :
    SmallEquation (cost n k) (plane x f) := by
  obtain ⟨J,hJ,M,hL,he,hm,hM,hf⟩ := clear_test h L
  letI := hJ
  have hd := Precision.totalDegree_le_of_test h
  have hc : f.support.card ≤ (k+1)^(n+1+1) := by
    refine (Precision.support_card_bound f).trans ?_
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_left (Nat.add_le_add_right hd 1) _
  have hu : k ≤ cost n k := by unfold cost; omega
  refine ⟨(degree hd).trans hu,J,hJ,M*N^k,?_,by positivity,?_,fun i => ?_⟩
  · exact he.trans ((Nat.mul_le_mul_right k hr).trans (by unfold cost; omega))
  · refine (Nat.mul_le_mul hM (Nat.pow_le_pow_left ht k)).trans ?_
    rw [← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have := Nat.mul_le_mul_left (k^2) hc
    unfold cost
    omega
  exact (bound hd hf (fun j => (hx j).of_le hL) i).mono (by unfold cost; omega) hu

end Slice

end Equation
end
end ZilberPink.Energy.Characters
