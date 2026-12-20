import ZilberPink.DriftLieEnd
import ZilberPink.IntegerRelationsTangent

/-!
# Arithmetic tangent directions of a marked frame and its parameter

The horizontal velocity at speed b is modified by the infinitesimal
right action of Z. Testing this tuple against its arithmetic relations
exactly characterizes realizability by a field derivation.
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Filter Set Function Infinitesimal
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r n : ℕ} {δ : ArithmeticDerivation} {F : ℂ → Mat r} {x : ℂ}

namespace LieTest
open EndHodge Specialization

def state (x : ℂ) (H : Mat r) : Vec (r*r+1) := Fin.cons x (pack H)

def velocity (F : ℂ → Mat r) (x b : ℂ) (Z : Mat r) : Vec (r*r+1) :=
  state b (b • deriv F x + F x * Z)

private theorem state_inj {t s : ℂ} {H K : Mat r} (h : state t H = state s K) : t = s ∧ H = K := by
  refine ⟨congrFun h 0,?_⟩
  have he : pack H = pack K := funext fun i => congrFun h i.succ
  simpa only [unpack_pack] using congrArg unpack he

private theorem derivative_state (δ : ArithmeticDerivation) (H : Mat r) :
    ArithmeticDerivation.evaluate (state x H) δ = state (δ x) (H.map δ) := by
  ext i
  cases i using Fin.cases
  · rfl
  rfl

theorem velocity_iff (hd : (F x).det ≠ 0) (b : ℂ) (Z : Mat r) :
    velocity F x b Z ∈ relationTangent (state x (F x)) ↔
      ∃ δ : ArithmeticDerivation, δ x = b ∧ discrepancy δ F (fun _ => 0) x = Z := by
  have hu := isUnit_iff_ne_zero.mpr hd
  rw [←ArithmeticDerivation.range_evaluate]
  constructor
  · rintro ⟨δ,hδ⟩
    rw [derivative_state,velocity] at hδ
    obtain ⟨he,hg⟩ := state_inj hδ
    refine ⟨δ,he,?_⟩
    rw [discrepancy,zero_mul,sub_zero,arithVel,he,hg,add_sub_cancel_left,←mul_assoc,nonsing_inv_mul _ hu,one_mul]
  rintro ⟨δ,rfl,rfl⟩
  refine ⟨δ,?_⟩
  rw [derivative_state,velocity,discrepancy,zero_mul,sub_zero,←mul_assoc,mul_nonsing_inv _ hu,one_mul,
    arithVel,add_sub_cancel]

end LieTest

end
end ZilberPink.Fuchsian.SpinSquare
