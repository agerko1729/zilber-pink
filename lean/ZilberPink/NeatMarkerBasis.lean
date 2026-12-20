import ZilberPink.LegendreTransition
import ZilberPink.ACNReduction

/-! Changes of sheet after recording the square-root signs modulo four. -/

namespace ZilberPink.Legendre.NeatMarker

open Patch PrincipalLevel
noncomputable section

abbrev M4 := Matrix (Fin 2) (Fin 2) (ZMod 4)

def red : G →* M4ˣ :=
  let f : G →* ZMat :=
    { toFun := fun g => (g : ZMat)
      map_one' := Matrix.SpecialLinearGroup.coe_one
      map_mul' := Matrix.SpecialLinearGroup.coe_mul }
  ((cast (ZMod 4)).toMonoidHom.comp f).toHomUnits

def lift (q a b : ℤ) : G :=
  ⟨!![1+a*b*q^2,a*q;b*q,1], by simp [Matrix.det_fin_two]; ring⟩

theorem switch_left (q a b : ℤ) (ha : a = 0 ∨ a = 2) (hb : b = 0 ∨ b = 2) :
    red (sheet q .left) * red (lift q (2-a) b) =
      red (sheet (-q) .left) * red (lift q a b) := by
  apply Units.ext
  change cast (ZMod 4) !![1,q;0,1] * cast (ZMod 4) !![1+(2-a)*b*q^2,(2-a)*q;b*q,1] =
    cast (ZMod 4) !![1,-q;0,1] * cast (ZMod 4) !![1+a*b*q^2,a*q;b*q,1]
  have h4 : (4 : ZMod 4) = 0 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;> simp [PrincipalLevel.cast,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num <;> ring_nf <;> try simp [h4]
  all_goals first | linear_combination 2 * (q : ZMod 4)^2 * h4 | linear_combination (q : ZMod 4) * h4

theorem switch_right (q a b : ℤ) (ha : a = 0 ∨ a = 2) (hb : b = 0 ∨ b = 2) :
    red (sheet q .right) * red (lift q a (2-b)) =
      red (sheet (-q) .right) * red (lift q a b) := by
  apply Units.ext
  change cast (ZMod 4) !![-q,-1;1,0] * cast (ZMod 4) !![1+a*(2-b)*q^2,a*q;(2-b)*q,1] =
    cast (ZMod 4) !![-(-q),-1;1,0] * cast (ZMod 4) !![1+a*b*q^2,a*q;b*q,1]
  have h4 : (4 : ZMod 4) = 0 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;> simp [PrincipalLevel.cast,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num <;> ring_nf <;> try simp [h4]
  all_goals first | linear_combination -(q : ZMod 4)^2 * h4 | linear_combination -(q : ZMod 4) * h4

end
end ZilberPink.Legendre.NeatMarker
