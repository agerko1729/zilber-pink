import ZilberPink.ACNTensor
import ZilberPink.ACNPeriodic
import ZilberPink.MHIndex

/-!
# Principal level for a change of integral marking

Congruence in the original representation implies that
periodic vectors in every augmented tensor power are fixed.
Integral changes of reference preserve the congruence.
-/

namespace ZilberPink.Coordinates

noncomputable section

open PrincipalLevel
variable {r : ℕ}

namespace RationalChange

def Principal (e : RationalChange r) (n : ℕ) : Prop :=
  ∃ A : Matrix (Fin r) (Fin r) ℤ, cast ℂ A = e.l ∧ AtLevel n A

variable {e t : RationalChange r} {n : ℕ}

theorem Principal.conjugate (ht : t.Principal n) (he : e.integral) :
    (e*t*e⁻¹).Principal n := by
  obtain ⟨A,hA,hL⟩ := ht
  choose B hB using he.1
  choose C hC using he.2
  let U : Matrix (Fin r) (Fin r) ℤ := B
  let W : Matrix (Fin r) (Fin r) ℤ := C
  have hU : cast ℂ U = e.l := Matrix.ext hB
  have hW : cast ℂ W = e.v := Matrix.ext hC
  have hUW : U*W = 1 := by
    have h : cast ℂ (U*W) = cast ℂ 1 := by rw [map_mul,hU,hW,e.lv,map_one]
    exact Matrix.ext fun i j => Int.cast_injective (congrFun (congrFun h i) j)
  refine ⟨U*A*W,?_,?_⟩
  · rw [map_mul,map_mul,hU,hA,hW,mul_l,mul_l,inv_l]
  · rw [AtLevel,map_mul,map_mul,hL,mul_one,← map_mul,hUW,map_one]

theorem principal_conjugate_iff (he : e.integral) : (e*t*e⁻¹).Principal n ↔ t.Principal n := by
  refine ⟨fun h => ?_,fun h => h.conjugate he⟩
  have ht := h.conjugate (e := e⁻¹) ⟨he.2,he.1⟩
  simpa [mul_assoc] using ht

open Tensor

private theorem cast_pow {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℤ) (p : ℕ) :
    cast ℂ (A^p) = (cast ℂ A)^p := map_pow _ _ _

theorem Principal.fixed_tensor (h : e.Principal n) (hn : n = 3 ∨ n = 4) {m k a : ℕ}
    {v : Word r m k → ℂ} (ha : 0 < a) (hv : (rho m k (e^a).l).mulVec v = v) :
    (rho m k e.l).mulVec v = v := by
  obtain ⟨A,hA,hL⟩ := h
  have he : cast ℂ (tensorOver m k A) = rho m k e.l := by rw [tensorOver_cast,hA,tensorOver_complex]
  rw [pow_l,rho_pow,← he] at hv
  rw [← he]
  apply (tensorOver_level m k hL).fixed hn ha
  rwa [cast_pow]

end RationalChange

end

end ZilberPink.Coordinates
