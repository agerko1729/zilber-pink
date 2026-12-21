import ZilberPink.BKUConstantGainCriterion
import ZilberPink.BKUAnchorSelect

/-!
# Choosing one collection of points meeting all optima

Suppose that arithmetic competitors are finite at each ordinary
power. For a given complex closed input, finiteness of all complex
optima is then equivalent to the existence of a set of points meeting
each optimum on which joint orbit gain is small at one positive arity.
The set of points need not be finite or algebraic.
-/

namespace ZilberPink.Coordinates.RelativeExcess

open Set ModelObj
noncomputable section
variable {B : ModelObj} {w : ℤ} (hb : B.M.StableOverAlgebraics) (W : WeightedVariation B.M w)

theorem gain_le_list (l : List B.X) {n : ℕ} (x : (origin.power B n).X)
    (hx : ∀ i, origin.slot B n i x ∈ l) :
    parameterGain hb W origin origin_stable n x ≤ gain hb W l := by
  let A := origin.power B l.length
  let D := origin.power B n
  let ha := origin.power_stable B origin_stable hb l.length
  let hd := origin.power_stable B origin_stable hb n
  choose s hs using fun i => (mem_iff_slot l _).mp (hx i)
  let f := regular_select B s
  have ht : selectSlots B n s (tuple l) = x :=
    slot_ext (B:=B) (n:=n) (fun i => (slot_select s i (tuple l)).trans (hs i))
  have he : f.imageClosure (ZilberPink.point (tuple l)) = ZilberPink.point x :=
    image_point (A:=A) (B:=D) f (singleton_subset_iff.mpr ht)
  exact (origin.joint B W n).V.envelopeGain_le_source (A:=A) (B:=D) hd ha f
    (select_act hb s) (represents_select W s) he.le

/-- Repeated points are allowed. The forward implication uses
finitely many representatives and no arithmetic hypothesis. -/
theorem finite_iff_gain_on_sites {A : Set B.X} (hA : IsClosed A)
    (hf : ∀ n : ℕ, 0 < n → CMSweep.ArithmeticCompetitors (S:=origin.power B n) (origin.joint B W n).V) :
    (optima W.V.data.e (inside A)).Finite ↔
      ∃ (n : ℕ) (S : Set B.X), 0 < n ∧ (∀ Z ∈ optima W.V.data.e (inside A), ((Z : Set B.X) ∩ S).Nonempty) ∧
        ∀ y : (origin.power B n).X, (∀ i, origin.slot B n i y ∈ S) →
          parameterGain hb W origin origin_stable n y < (n:ℤ) := by
  classical
  constructor
  · intro hh
    let e := fun Z : Subvariety B.X => Z.isIrreducible.1.choose
    let S := e '' optima W.V.data.e (inside A)
    let l := (hh.image e).toFinset.toList
    refine ⟨(gain hb W l).toNat + 1,S,by omega,?_,?_⟩
    · exact fun Z hZ => ⟨e Z,Z.isIrreducible.1.choose_spec,mem_image_of_mem e hZ⟩
    intro y hy
    have ht := gain_le_list hb W l y
      (fun i => Finset.mem_toList.mpr ((hh.image e).mem_toFinset.mpr (hy i)))
    omega
  rintro ⟨n,S,hn,hS,hg⟩
  exact (finite_meeting_of_power_gain hb W hA hn (hf n hn) hg).subset (fun Z hZ => ⟨hZ,hS Z hZ⟩)

end
end ZilberPink.Coordinates.RelativeExcess
