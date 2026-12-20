import ZilberPink.SpinProductMoving
import ZilberPink.SpinProductList
import ZilberPink.JointDominanceMinimal

/-! Removing fixed summands when the represented system has full monodromy. -/

namespace ZilberPink.Coordinates.SpinProduct

open Fuchsian.SpinSquare.Dimension Set WeightedVariation
noncomputable section

variable {B : ModelObj} {w : ℤ} {r : ℕ}

def HasTernaryIdeals (V : Variation B.M r) : Prop :=
  ∃ (z : B.X) (D : V.MonodromySplit B.smooth z), TernaryIdeals D

theorem HasTernaryIdeals.of_period_zero {V : Variation B.M r} (hp : V.data.p (whole B.X) = 0) :
    HasTernaryIdeals V := by
  let z := Classical.arbitrary B.X
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth B.smooth z
  have hz : lieSpace (V.rational_algebraicMonodromy z) = ⊥ :=
    Submodule.finrank_eq_zero.mp (V.monodromyDimension_zero_of_period_zero z hp)
  refine ⟨z,D,fun J hJ => (hJ.ne_bot ?_).elim⟩
  refine bot_unique fun X _ => ?_
  exact Subtype.ext (hz.le (D.movingLie_complex.le X.property))

open MovingField SpinSweep

private theorem shuffle (A C U D : WeightedVariation B.M 0) :
    ((A.plus C).plus (U.plus D)).V.LocalHodgeRepresentation ((A.plus U).plus (C.plus D)).V := by
  have hl := left (A.plus C) (U.plus D)
  have hr := right (A.plus C) (U.plus D)
  exact representation_pair (representation_pair (hl.trans (left A C)) (hr.trans (left U D)))
    (representation_pair (hl.trans (right A C)) (hr.trans (right U D)))

theorem separate (L : List (WeightedVariation B.M w)) (h : ∀ U ∈ L, HasTernaryIdeals U.V) :
    ∃ (K : List (WeightedVariation B.M 0)) (C : WeightedVariation B.M 0),
      (∀ A ∈ K, FullTernary A.V) ∧ C.V.data.p (whole B.X) = 0 ∧ Preserves (sum L) ((sum K).plus C) := by
  induction L with
  | nil =>
    let U := empty B.M 0
    have hp : (empty B.M w).V.LocalHodgeRepresentation U.V := representation_empty _ _
    exact ⟨[],U,by simp,rfl,Preserves.of_both (representation_pair hp hp) (representation_empty _ _)⟩
  | cons W L ih =>
    obtain ⟨K,D,hK,hD,hL⟩ := ih fun U hU => h U (List.mem_cons_of_mem _ hU)
    obtain ⟨z,G,hG⟩ := h W (List.mem_cons_self ..)
    let A := G.moving.weighted
    let C := G.fixed.weighted
    refine ⟨A::K,C.plus D,by simp only [List.forall_mem_cons];exact ⟨full_moving hG,hK⟩,?_,?_⟩
    · rw [←JointGrowth.slope_zero_iff,JointGrowth.slope_plus_fixed C D hD (whole B.X).isIrreducible.1]
      exact (JointGrowth.slope_zero_iff C _).mpr G.zero
    exact ((Preserves.joint G).plus hL).trans
      (Preserves.of_both (shuffle A C (sum K) D) (shuffle A (sum K) C D))

open AffinePrincipal
variable {d : ℕ} {p : PrimeChart.Pol d} (hp : p ≠ 0) (h : PrimeChart.ArithmeticProjection.Algebraic p)
    (L : List (WeightedVariation (obj p hp).M w))
    (hl : ∀ U ∈ L, HasTernaryIdeals (B:=obj p hp) U.V)
    {V : Variation (obj p hp).M r} (hv : (sum L).V.LocalHodgeRepresentation V) {z : (obj p hp).X}

include h hl hv

theorem principal_represented (hw : V.weight = 0) (hf : V.FullMonodromyLie (obj p hp).smooth z) :
    V.ArithmeticSpecials (B:=obj p hp) := by
  obtain ⟨K,C,hK,hC,he⟩ := separate (B:=obj p hp) L hl
  exact he.full_specials hC hv hw hf (principal_list hp h K hK)

theorem principal_moving (D : V.MonodromySplit (obj p hp).smooth z) :
    D.moving.variation.ArithmeticSpecials (B:=obj p hp) :=
  principal_represented hp h L hl (hv.trans (V.endSubsystem_representation _ z D.moving)) rfl D.fullLie

theorem principal_represented_full (hf : V.FullMonodromyLie (obj p hp).smooth z) :
    V.ArithmeticSpecials (B:=obj p hp) := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth (obj p hp).smooth z
  let U : WeightedVariation (obj p hp).M V.weight := ⟨r,V,rfl⟩
  have he : Preserves (B:=obj p hp) U D.moving.weighted :=
    ⟨V.endSubsystem_representation _ z D.moving,congrFun (hf.moving_orbit D).symm⟩
  exact he.specials (principal_moving hp h L hl hv D)

theorem principal_represented_filling (hf : V.data.a (whole _) ≤ V.data.p (whole _)) :
    V.ArithmeticSpecials (B:=obj p hp) := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth (obj p hp).smooth (Classical.arbitrary (obj p hp).X)
  let U : WeightedVariation (obj p hp).M V.weight := ⟨r,V,rfl⟩
  exact (Preserves.moving (B:=obj p hp) (U:=U) D hf).specials (principal_moving hp h L hl hv D)

end
end ZilberPink.Coordinates.SpinProduct
