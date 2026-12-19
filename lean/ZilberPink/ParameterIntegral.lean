import ZilberPink.ParameterPair
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Denominators of roots of monic equations
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Polynomial
namespace Equation

variable {L : Type*} [Field L] {p : Polynomial L} {z : L}

theorem root_integral (hm : p.Monic) (hc : ∀ i, IsIntegral ℤ (p.coeff i))
    (hz : p.eval z = 0) : IsIntegral ℤ z := by
  let R := integralClosure ℤ L
  have h : p ∈ lifts (algebraMap R L) := (lifts_iff_coeff_lifts _).mpr fun i => ⟨⟨_,hc i⟩,rfl⟩
  obtain ⟨f,hf,_,he⟩ := lifts_and_natDegree_eq_and_monic h hm
  have hi : IsIntegral R z := ⟨f,he,by rwa [eval₂_eq_eval_map,hf]⟩
  exact isIntegral_trans z hi

theorem clear_root (hm : p.Monic) (N : ℕ)
    (hc : ∀ i, IsIntegral ℤ ((N:L)*p.coeff i)) (hz : p.eval z = 0) : IsIntegral ℤ ((N:L)*z) := by
  have hn : IsIntegral ℤ (N:L) := by simpa using isIntegral_algebraMap (A := L) (x := (N:ℤ))
  refine root_integral ((monic_scaleRoots_iff (N:L)).mpr hm) ?_ (by rw [scaleRoots_eval_mul,hz,mul_zero])
  intro i
  rw [coeff_scaleRoots]
  rcases lt_trichotomy i p.natDegree with hi|rfl|hi
  · rw [show p.natDegree - i = (p.natDegree-i-1)+1 by omega,pow_succ',← mul_assoc,mul_comm (p.coeff i)]
    exact (hc i).mul (hn.pow _)
  · simpa [hm.leadingCoeff] using hn.pow 0
  · simpa [coeff_eq_zero_of_natDegree_lt hi] using hn.sub hn

end Equation

end
end ZilberPink.Energy.Characters
