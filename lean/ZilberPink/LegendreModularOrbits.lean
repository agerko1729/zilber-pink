import ZilberPink.LegendreModularInvariant
import ZilberPink.CMClassAction
import ZilberPink.LegendreExceptions

/-!
# The modular invariant separates integral orbits

Every period class in the upper half-plane occurs among the Legendre
parameters. A parameter is exceptional exactly when its j-value is
the modular invariant of an imaginary-quadratic argument.
-/

namespace ZilberPink.Legendre

open scoped UpperHalfPlane MatrixGroups
open Coordinates.UpperCharts
noncomputable section

namespace Delta

theorem J_eq_iff {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    J z = J w ↔ ∃ A : SL(2,ℤ), CM.frac A w = z := by
  let a : ℍ := ⟨z,hz⟩
  let b : ℍ := ⟨w,hw⟩
  constructor
  · intro h
    have he : Modular.project a = Modular.project b :=
      Modular.homeomorph.injective (congrArg (· + 768) h)
    obtain ⟨A,hA⟩ := Modular.project_eq.mp he
    exact ⟨A,(CM.frac_smul A b).trans (congrArg UpperHalfPlane.coe hA)⟩
  rintro ⟨A,rfl⟩
  exact modular_J.frac A hw

theorem points_of_J_eq {z w : ℂ} (hz : 0 < z.im) {m : ℕ} (hw : w ∈ CM.Points m)
    (he : J z = J w) : z ∈ CM.Points m := by
  obtain ⟨A,rfl⟩ := (J_eq_iff hz (CM.points_upper hw)).mp he
  exact CM.points_frac hw A

theorem quadratic_of_J_eq {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (hq : QuadraticSlope w)
    (he : J z = J w) : QuadraticSlope z := by
  obtain ⟨m,_,h⟩ := CM.exists_primitivePoints hw hq
  exact CM.points_quadratic (points_of_J_eq hz (CM.primitivePoints_subset m h) he)

theorem exists_period {z : ℂ} (hz : 0 < z.im) :
    ∃ x : ℂ, x ≠ 0 ∧ x ≠ 1 ∧ ∃ A : SL(2,ℤ), CM.frac A ((Patch.pick x).value x) = z := by
  obtain ⟨x,hx,hx',he⟩ := exists_jInvariant (J z + 768)
  have hi := Patch.covers hx hx'
  refine ⟨x,hx,hx',(J_eq_iff hz ((Patch.pick x).positive_value hi)).mp ?_⟩
  exact add_right_cancel (he.symm.trans (J_patch _ hi).symm)

end Delta

theorem exceptional_iff_singular_modulus {x : ℂ} (h₀ : x ≠ 0) (h₁ : x ≠ 1) :
    x ∈ exceptional ↔ ∃ z : ℂ, 0 < z.im ∧ QuadraticSlope z ∧ jInvariant x = Delta.J z + 768 := by
  have hi := Patch.covers h₀ h₁
  have ha := (Patch.pick x).positive_value hi
  have he := Delta.J_patch (Patch.pick x) hi
  constructor
  · exact fun h => ⟨_,ha,h.2.2,he.symm⟩
  rintro ⟨w,hw,hq,hj⟩
  exact ⟨h₀,h₁,Delta.quadratic_of_J_eq ha hw hq (add_right_cancel (he.trans hj))⟩

theorem jInvariant_exceptional :
    jInvariant '' exceptional = (fun z : ℂ => Delta.J z + 768) '' {z : ℂ | 0 < z.im ∧ QuadraticSlope z} := by
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨w,hw,hq,he⟩ := (exceptional_iff_singular_modulus hx.1 hx.2.1).mp hx
    exact ⟨w,⟨hw,hq⟩,he.symm⟩
  rintro ⟨w,⟨hw,hq⟩,rfl⟩
  obtain ⟨x,hx,hx',he⟩ := exists_jInvariant (Delta.J w + 768)
  exact ⟨x,(exceptional_iff_singular_modulus hx hx').mpr ⟨w,hw,hq,he⟩,he⟩

end
end ZilberPink.Legendre
