import ZilberPink.BKUFieldMinimum
import ZilberPink.BKUFieldMatching
import ZilberPink.BKUFieldDescent

/-!
# Allowing an error in the filtered rank of the Lie projector
-/

namespace ZilberPink.Coordinates.FieldProjector

open Function Set Filter
open scoped Topology
noncomputable section

open EndHodge GradingProjector
variable {B : ModelObj} {r s : ℕ} {V : Variation B.M r} {x : B.X}

variable {hb : B.M.StableOverAlgebraics} {L : B.M.ImmersedPlot (whole B.X) x s}
    (D : V.ArithmeticPatch L) (P : ProjectiveModel.FieldProjection hb L)

theorem rank_le_of_linear (T : Candidate (B:=B) V x)
    (h : ¬ D.projectorPatch.LinearFailure P T.u) :
    V.data.a (hb.envelope (ZilberPink.point x)) ≤ T.rank := by
  apply (minimum_short D P).2
  have he : D.projectorPatch.ShortSlots P T.u := by
    by_contra hn
    exact h (D.projectorPatch.linearFailure_of_not_short P rfl T.real T.central hn)
  exact ⟨T,he,rfl⟩

theorem rank_le_of_match (T : Candidate (B:=B) V x)
    (h : D.projectorPatch.FirstOrderMatch P T.u) :
    V.data.a (hb.envelope (ZilberPink.point x)) ≤ T.rank :=
  rank_le_of_linear D P T h.not_failure

/-- A system, one chart and one projector. The permitted error in
the filtered rank need not be zero. -/
def LinearAt (hb : B.M.StableOverAlgebraics) (V : Variation B.M r) (x : B.X) (c : ℤ) : Prop :=
  ∃ (s : ℕ) (L : B.M.ImmersedPlot (whole B.X) x s) (D : V.ArithmeticPatch L)
    (P : ProjectiveModel.FieldProjection hb L) (T : Candidate (B:=B) V x),
    T.rank ≤ V.pointOrbitRank x + c ∧ ¬ D.projectorPatch.LinearFailure P T.u

variable {c : ℤ}

theorem LinearAt.bound (h : LinearAt hb V x c) :
    V.data.a (hb.envelope (ZilberPink.point x)) ≤ V.pointOrbitRank x + c := by
  obtain ⟨_,_,D,P,T,ht,hm⟩ := h
  exact (rank_le_of_linear D P T hm).trans ht

/-- The test may be made on another base. Only the chosen point
must lift, and only the pullback of the source has to be represented.
The comparison is made at the lift with the *source* allowance. -/
def LiftLinear (hb : B.M.StableOverAlgebraics) (V : Variation B.M r) (x : B.X) (c : ℤ) : Prop :=
  ∃ (A : ModelObj) (ha : A.M.StableOverAlgebraics) (f : A.X → B.X)
    (hf : A.M.RegularInCharts B.M f) (y : A.X) (s : ℕ) (W : Variation A.M s),
    (∀ σ t, f (ha.act σ t) = hb.act σ (f t)) ∧ f y = x ∧
    W.LocalHodgeRepresentation (V.pullback hf) ∧ LinearAt ha W y c

theorem LiftLinear.bound (h : LiftLinear hb V x c) :
    V.data.a (hb.envelope (ZilberPink.point x)) ≤ V.pointOrbitRank x + c := by
  obtain ⟨A,ha,f,hf,y,_,W,he,rfl,hq,ht⟩ := h
  have hv := hq.increment A.smooth (ha.le_envelope (ZilberPink.point y))
  rw [V.point_envelope_pullback hb ha hf he y,(V.pullback hf).domain_point,W.domain_point,
    V.pullback_pointOrbitRank] at hv
  have hm := ht.bound
  omega

theorem LinearAt.lift (h : LinearAt hb V x c) : LiftLinear hb V x c :=
  ⟨B,hb,id,B.M.regular_id,x,r,V,fun _ _ => rfl,rfl,Variation.LocalHodgeRepresentation.refl V,h⟩

end
end ZilberPink.Coordinates.FieldProjector
