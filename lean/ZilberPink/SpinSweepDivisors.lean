import ZilberPink.PairDropField
import ZilberPink.EALow

/-! Beyond codimension one, small pairs have zero orbit dimension on a special subvariety. -/

namespace ZilberPink.Coordinates.SpinSweep

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ}

theorem pair_of_divisors (hb : B.M.StableOverAlgebraics) (A D : WeightedVariation B.M w)
    (ha : A.V.ArithmeticSpecials) (hd : D.V.ArithmeticSpecials)
    (hr : (A.plus D).V.data.a (whole B.X) ≤ 2)
    (hh : ∀ Y ∈ (A.plus D).V.data.special, sdim Y + 1 = sdim (whole B.X) →
      Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)) : (A.plus D).V.ArithmeticSpecials := by
  intro Y hY
  by_cases h : Y = whole B.X
  · subst Y
    exact B.M.definedOverAlgebraics_univ
  by_cases h₁ : sdim Y + 1 = sdim (whole B.X)
  · exact hh Y hY h₁
  let W := (A.plus D).V
  have hl := sdim_strictMono (B.M.height_lt_top (whole B.X)) (lt_of_le_of_ne (le_whole Y) h)
  have hu : sdim (whole B.X) - sdim Y ≤ W.data.a (whole B.X) - W.data.a Y :=
    (W.data_bounds B.smooth).codim_le hY (le_whole Y)
  change W.data.a (whole B.X) ≤ 2 at hr
  have h₂ : W.data.a Y ≤ 0 := by omega
  have h₃ : A.V.data.a Y ≤ W.data.a Y := (MovingField.left A D).orbit_le Y
  have h₄ : D.V.data.a Y ≤ W.data.a Y := (MovingField.right A D).orbit_le Y
  have he : W.data.a (hb.envelope Y) ≤ A.V.data.a (hb.envelope Y) + D.V.data.a (hb.envelope Y) :=
    A.V.directSum_domain_le D.V (A.weight.trans D.weight.symm) _
  rw [ha.domain_envelope hb,hd.domain_envelope hb] at he
  apply (hb.envelope_eq_iff Y).mp
  rcases (hb.le_envelope Y).eq_or_lt with heq | hlt
  · exact heq.symm
  have hg := W.domain_lt_of_special_smooth B.smooth hY hlt
  omega

end
end ZilberPink.Coordinates.SpinSweep
