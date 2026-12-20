import Mathlib.Algebra.Quaternion
import ZilberPink.MeridianLimitTransport

/-!
# The action of complex quaternions on the three imaginary coordinates
-/

namespace ZilberPink.Fuchsian.FrickeSpin

open Matrix Coordinates
noncomputable section

abbrev H := Quaternion ℂ

def pure (v : Vec 3) : H := ⟨0,v 0,v 1,v 2⟩

theorem pure_injective : Function.Injective pure := by
  intro v u h
  funext i
  fin_cases i
  · exact congrArg (fun a : H => a.imI) h
  · exact congrArg (fun a : H => a.imJ) h
  exact congrArg (fun a : H => a.imK) h

def spin (q : H) : Mat 3 :=
  let a := q.re
  let b := q.imI
  let c := q.imJ
  let d := q.imK
  !![a^2+b^2-c^2-d^2,2*(b*c-a*d),2*(b*d+a*c);
    2*(b*c+a*d),a^2-b^2+c^2-d^2,2*(c*d-a*b);
    2*(b*d-a*c),2*(c*d+a*b),a^2-b^2-c^2+d^2]

theorem pure_spin (q : H) (v : Vec 3) : pure ((spin q).mulVec v) = q * pure v * star q := by
  ext <;> simp [pure,spin,mulVec,dotProduct,Fin.sum_univ_three] <;> ring

theorem spin_one : spin 1 = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  apply pure_injective
  simp only [pure_spin,one_mul,star_one,mul_one,one_mulVec]

theorem spin_mul (u v : H) : spin (u*v) = spin u * spin v := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  apply pure_injective
  simp only [← mulVec_mulVec,pure_spin,star_mul,mul_assoc]

theorem spin_trace (u : H) : (spin u).trace = 4*u.re^2 - Quaternion.normSq u := by
  simp [spin,Matrix.trace,Fin.sum_univ_three,Quaternion.normSq_def']
  ring

theorem normSq_pure (v : Vec 3) : Quaternion.normSq (pure v) = v ⬝ᵥ v := by
  simp [pure,Quaternion.normSq_def',dotProduct,Fin.sum_univ_three,pow_two]

theorem spin_pure (u v : Vec 3) :
    (spin (pure u)).mulVec v = (2*(u ⬝ᵥ v)) • u - (u ⬝ᵥ u) • v := by
  funext i
  fin_cases i <;> simp [spin,pure,mulVec,dotProduct,Fin.sum_univ_three] <;> ring

end
end ZilberPink.Fuchsian.FrickeSpin
