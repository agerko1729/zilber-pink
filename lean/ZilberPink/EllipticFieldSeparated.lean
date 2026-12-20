import ZilberPink.EllipticFieldBlocks
import ZilberPink.FrozenOneArithmeticSquare
import ZilberPink.SlopeMonodromyDimension

/-!
# Separating elliptic factors with nonarithmetic constant periods

The nonconstant part is a local representation of the
original system. Reattaching the period-zero part supplies
a local representation in the reverse direction.
-/

namespace ZilberPink.Coordinates.EllipticField

open Set Legendre Factors WeightedVariation
noncomputable section
variable {B : ModelObj} {hb : B.M.StableOverAlgebraics}

def Separated (h : B.M.StableOverAlgebraics) (W : WeightedVariation B.M 1) : Prop :=
  ∃ U C : WeightedVariation B.M 1, Blocks h U ∧ C.V.data.p (whole B.X) = 0 ∧
    W.V.LocalHodgeRepresentation U.V ∧ (U.plus C).V.LocalHodgeRepresentation W.V

namespace Separated

variable {W V : WeightedVariation B.M 1}

private theorem left (U C : WeightedVariation B.M 1) : (U.plus C).V.LocalHodgeRepresentation U.V :=
  (U.V.directSum_quotient_left C.V (U.weight.trans C.weight.symm)).representation

private theorem right (U C : WeightedVariation B.M 1) : (U.plus C).V.LocalHodgeRepresentation C.V :=
  (U.V.directSum_quotient_right C.V (U.weight.trans C.weight.symm)).representation

theorem of_blocks (h : Blocks hb W) : Separated hb W :=
  ⟨W,empty B.M 1,h,rfl,.refl _,left W _⟩

theorem of_zero (h : W.V.data.p (whole B.X) = 0) : Separated hb W :=
  ⟨empty B.M 1,W,Blocks.empty,h,representation_empty W.V 1,right _ W⟩

theorem plus (h : Separated hb W) (g : Separated hb V) : Separated hb (W.plus V) := by
  obtain ⟨U,C,hU,hC,hu,hc⟩ := h
  obtain ⟨T,D,hT,hD,ht,hd⟩ := g
  have hp : (C.plus D).V.data.p (whole B.X) = 0 := by
    rw [← JointGrowth.slope_zero_iff,JointGrowth.slope_plus_fixed C D hD (whole B.X).isIrreducible.1]
    exact (JointGrowth.slope_zero_iff C _).mpr hC
  refine ⟨U.plus T,C.plus D,hU.plus hT,hp,representation_plus hu ht,?_⟩
  have hl := left (U.plus T) (C.plus D)
  have hr := right (U.plus T) (C.plus D)
  exact representation_pair ((representation_pair (hl.trans (left U T)) (hr.trans (left C D))).trans hc)
    ((representation_pair (hl.trans (right U T)) (hr.trans (right C D))).trans hd)

theorem of_elliptic (hB : AlgebraicLines B) {V : Variation B.M 2} (hV : V.IsElliptic) : Separated hb hV.weighted := by
  have hz : 0 ≤ V.data.p (whole B.X) := Int.natCast_nonneg _
  rcases hz.eq_or_lt with h | h
  · exact of_zero h.symm
  exact of_blocks (Blocks.of_elliptic hB hV h)

theorem ellipticSum (hB : AlgebraicLines B) {d : ℕ} {V : Fin d → Variation B.M 2}
    (hV : ∀ i, (V i).IsElliptic) : Separated hb (Factors.ellipticSum hV) := by
  induction d with
  | zero => exact of_blocks Blocks.empty
  | succ d ih =>
    have hr := ih (fun i => hV i.succ)
    unfold Factors.ellipticSum joint
    rw [List.ofFn_succ]
    exact plus (of_elliptic hB (hV 0)) hr

theorem finiteOptima_of_square (h : Separated hb W)
    (hf : CMSweep.ArithmeticCompetitors (S:=B.product B) (W.V.productSum W.V rfl)) : W.V.FiniteOptima := by
  obtain ⟨U,C,hu,hc,hw,hv⟩ := h
  let a := B.M.regular_fst B.M
  let b := B.M.regular_snd B.M
  have hs : (W.V.productSum W.V rfl).LocalHodgeRepresentation (U.V.productSum U.V rfl) :=
    representation_plus (U:=pullback b W) (W:=pullback a W) (U':=pullback b U) (W':=pullback a U)
      (hw.pullback b) (hw.pullback a)
  have hA : (B.product B).M.StableOverAlgebraics := B.M.stableOverAlgebraics_segre B.M hb hb
  have hU : (U.V.productSum U.V rfl).FiniteOptima :=
    (hu.square_specials.finiteOptima_iff_arithmetic_drops hA).mpr
      ((CMSweep.arithmeticCompetitors_iff hA _).mp (hf.representation hs))
  exact hv.finiteOptima B.smooth (FrozenOne.fixed_of_square U U C B.M.regular_id hU (.refl _) hc)

end Separated
end
end ZilberPink.Coordinates.EllipticField
