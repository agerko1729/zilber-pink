import ZilberPink.BBTSquareCurve
import ZilberPink.LegendreReciprocalIdentity

/-!
# The reciprocal curve in the plane of modular invariants
-/

namespace ZilberPink.Legendre.Reciprocal

open Coordinates ComplexGerms Set Filter
open scoped Topology
noncomputable section

def hyperbola : Set (Vec 2) := {p | (p 0 - 1728)*(p 1 - 1728) = 1728^2}

theorem closed_hyperbola : IsClosed hyperbola := isClosed_eq (by fun_prop) continuous_const

theorem first_ne {p : Vec 2} (hp : p ∈ hyperbola) : p 0 ≠ 1728 := by
  intro h
  unfold hyperbola at hp
  norm_num [h] at hp

private def row (x : ℂ) : Vec 2 := ![x,1728 + 1728^2/(x-1728)]

private theorem row_mem {x : ℂ} (h : x ≠ 1728) : row x ∈ hyperbola := by
  change (x-1728)*(1728 + 1728^2/(x-1728)-1728) = _
  field_simp [sub_ne_zero.mpr h]
  ring

theorem eq_of_first {p q : Vec 2} (hp : p ∈ hyperbola) (hq : q ∈ hyperbola) (he : p 0 = q 0) : p = q := by
  have hn := sub_ne_zero.mpr (first_ne hq)
  change (p 0-1728)*(p 1-1728) = _ at hp
  rw [he] at hp
  have hh := mul_left_cancel₀ hn (hp.trans hq.symm)
  funext i
  fin_cases i
  · exact he
  · exact sub_left_inj.mp hh

theorem regular_hyperbola {p : Vec 2} (hp : p ∈ hyperbola) : RegularAt hyperbola p 1 := by
  have hn := first_ne hp
  have he : row (p 0) = p := eq_of_first (row_mem hn) hp rfl
  have ha : AnalyticAt ℂ row (p 0) := by
    apply AnalyticAt.pi
    intro i
    fin_cases i
    · exact analyticAt_id
    · exact analyticAt_const.add (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hn))
  rw [← he]
  apply ModularSquare.regular_of_inverse ha (g := fun t => t 0)
    (analyticAt_pi_iff.mp analyticAt_id 0)
  · exact (eventually_ne_nhds hn).mono fun _ h => ⟨row_mem h,rfl⟩
  exact Eventually.of_forall fun _ h => eq_of_first (row_mem (first_ne h)) h rfl

end
end ZilberPink.Legendre.Reciprocal
