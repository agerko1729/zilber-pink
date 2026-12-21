import ZilberPink.BKUConstantGainFamily
import ZilberPink.BKUConstantGainPower

/-!
# An ordinary power test for all complex optima

At a single positive arity, test arithmetic competitors and bound
the orbit gain of each tuple by strictly less than the arity.
All closed inputs on the original base then have finitely many
complex optima.
-/

namespace ZilberPink.Coordinates

open ModelObj Set
noncomputable section

variable {B : ModelObj} {w u : ℤ} (hb : B.M.StableOverAlgebraics)

namespace RelativeExcess

variable (W : WeightedVariation B.M w) {n : ℕ}

/-- Finiteness for the optimal subvarieties meeting any prescribed
set of sites. Only tuples formed from those sites are tested. -/
theorem finite_meeting_of_power_gain {A S : Set B.X} (hA : IsClosed A) (hn : 0 < n)
    (hf : CMSweep.ArithmeticCompetitors (S:=origin.power B n) (origin.joint B W n).V)
    (hg : ∀ y : (origin.power B n).X, (∀ i, origin.slot B n i y ∈ S) →
      parameterGain hb W origin origin_stable n y < (n:ℤ)) :
    {Z ∈ optima W.V.data.e (inside A) | ((Z : Set B.X) ∩ S).Nonempty}.Finite := by
  by_contra hi
  obtain ⟨D,R,b,hd,hr,hc,he⟩ := B.exists_coefficient_family hA
  have hs : IsClosed (R b) := hr.symm ▸ hA
  have hi' : {Z ∈ optima W.V.data.e (inside (R b)) | ((Z : Set B.X) ∩ S).Nonempty}.Infinite := by
    rw [hr]
    exact hi
  obtain ⟨x,_,_,hxS,hx⟩ := large_gain_of_infinite hb W D hd R b hc (he hb) hs S hi' hf
  obtain ⟨y,hyS,hy⟩ := exists_power_gain hb W D hd hn le_rfl x
  have ht : ∀ i, origin.slot B n i y ∈ S := by
    intro i
    obtain ⟨j,hj⟩ := hyS i
    rw [hj]
    exact hxS j
  exact (hg y ht).not_ge (hx.trans hy)

theorem finiteOptima_of_power_gain (hn : 0 < n)
    (hf : CMSweep.ArithmeticCompetitors (S:=origin.power B n) (origin.joint B W n).V)
    (hg : ∀ y : (origin.power B n).X, parameterGain hb W origin origin_stable n y < (n:ℤ)) :
    W.V.FiniteOptima := by
  intro A hA
  exact (finite_meeting_of_power_gain hb W (S:=univ) hA hn hf (fun y _ => hg y)).subset
    (fun Z hZ => ⟨hZ,by rw [inter_univ];exact Z.isIrreducible.1⟩)

end RelativeExcess

namespace ConstantGain

variable (V C : WeightedVariation B.M w) {W : WeightedVariation B.M u}
    (hc : C.V.data.p (whole B.X) = 0)
    (h : (V.plus C).V.LocalHodgeRepresentation W.V) (hs : PairDrop.SquareSpecials V)

include hb hc h hs in
/-- It suffices to test arithmetic competitors on a single ordinary
power of the represented variation. The exponent must exceed the
constant summand's generic orbit dimension. -/
theorem finiteOptima {n : ℕ} (ha : C.V.data.a (whole B.X) < n)
    (hf : CMSweep.ArithmeticCompetitors (S:=origin.power B n) (origin.joint B W n).V) :
    W.V.FiniteOptima := by
  have hn : 0 ≤ C.V.data.a (whole B.X) := Int.natCast_nonneg _
  exact RelativeExcess.finiteOptima_of_power_gain hb W (by omega) hf
    (fun y => (joint_gain_le_constant V C hc h origin n hb origin_stable hs _).trans_lt ha)

end ConstantGain
end
end ZilberPink.Coordinates
