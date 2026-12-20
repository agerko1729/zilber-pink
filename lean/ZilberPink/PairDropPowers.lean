import ZilberPink.PairDropField
import ZilberPink.SPPowerArithmetic
import ZilberPink.SPJointPowers
import ZilberPink.MovingFieldRank

/-!
# Arithmetic special subvarieties of all powers from a square

If the special subvarieties on the external square of a
variation are arithmetic, the same holds for every list
of its equivariant regular pullbacks to a stable base.
-/

namespace ZilberPink.Coordinates.PairDrop

open Set WeightedVariation
noncomputable section
variable {A B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w)

def SquareSpecials : Prop := Variation.ArithmeticSpecials (B:=B.product B) (W.V.productSum W.V rfl)

variable (hb : B.M.StableOverAlgebraics) (ha : A.M.StableOverAlgebraics)

def ArithmeticPullback (U : WeightedVariation A.M w) : Prop :=
  ∃ (f : A.X → B.X) (hf : A.M.RegularInCharts B.M f),
    (∀ σ x, f (ha.act σ x) = hb.act σ (f x)) ∧ U = pullback hf W

theorem pair_arithmetic (h : SquareSpecials W) {U V : WeightedVariation A.M w}
    (hu : ArithmeticPullback W hb ha U) (hv : ArithmeticPullback W hb ha V) : (U.plus V).V.ArithmeticSpecials := by
  obtain ⟨f,hf,he,rfl⟩ := hu
  obtain ⟨g,hg,he',rfl⟩ := hv
  have hk : A.M.RegularInCharts (B.product B).M (fun x => ⟨g x,f x⟩) := hg.segreMk hf
  have hs : (B.product B).M.StableOverAlgebraics := B.M.stableOverAlgebraics_segre B.M hb hb
  have hh (σ : ArithmeticAut) (x : A.X) :
      (⟨g (ha.act σ x),f (ha.act σ x)⟩ : (B.product B).X) = hs.act σ ⟨g x,f x⟩ :=
    (ProjectiveModel.Product.ext (he' σ x) (he σ x)).trans (B.M.act_segre B.M hb hb σ ⟨g x,f x⟩).symm
  exact Variation.ArithmeticSpecials.pullback h hk ha hs hh

theorem list_arithmetic (h : SquareSpecials W) (L : List (WeightedVariation A.M w))
    (hL : ∀ U ∈ L, ArithmeticPullback W hb ha U) : (sum L).V.ArithmeticSpecials :=
  (arithmetic_iff ha L).mpr fun U hu V hv => pair_arithmetic W hb ha h (hL U hu) (hL V hv)

theorem square_iff_lists : SquareSpecials W ↔ ∀ (A : ModelObj) (hA : A.M.StableOverAlgebraics)
    (L : List (WeightedVariation A.M w)), (∀ U ∈ L, ArithmeticPullback W hb hA U) → (sum L).V.ArithmeticSpecials := by
  refine ⟨fun h A hA L => list_arithmetic W hb hA h L,fun h => ?_⟩
  have hs : (B.product B).M.StableOverAlgebraics := B.M.stableOverAlgebraics_segre B.M hb hb
  let f := B.M.regular_fst B.M
  let g := B.M.regular_snd B.M
  have hf : ArithmeticPullback (A:=B.product B) W hb hs (pullback f W) :=
    ⟨_,f,fun σ x => congrArg ProjectiveModel.Product.fst (B.M.act_segre B.M hb hb σ x),rfl⟩
  have hg : ArithmeticPullback (A:=B.product B) W hb hs (pullback g W) :=
    ⟨_,g,fun σ x => congrArg ProjectiveModel.Product.snd (B.M.act_segre B.M hb hb σ x),rfl⟩
  have hh := h (B.product B) hs [pullback g W,pullback f W] (by
    intro U hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hg
    rw [List.mem_singleton.mp hu]
    exact hf)
  exact (arithmetic_iff hs _).mp hh _ (List.mem_cons_self ..) _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

include hb in
theorem power_arithmetic (h : SquareSpecials W) (D : ModelObj) (hd : D.M.StableOverAlgebraics) (n : ℕ) :
    (D.joint B W n).V.ArithmeticSpecials := by
  apply list_arithmetic W hb (D.power_stable B hd hb n) h (D.slotList B W n)
  intro U hU
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hU
  exact ⟨_,D.slot_regular B n j,fun σ x => D.slot_act B hd hb n σ j x,rfl⟩

theorem moving_arithmetic (h : SquareSpecials W) (L : List (WeightedVariation A.M w))
    (hL : ∀ U ∈ L, ArithmeticPullback W hb ha U) (C : WeightedVariation A.M w)
    (hc : C.V.data.p (whole A.X) = 0) {r : ℕ} {T : Variation A.M r} {z : A.X}
    (hq : ((sum L).plus C).V.LocalHodgeRepresentation T) (D : T.MonodromySplit A.smooth z) :
    D.moving.variation.ArithmeticSpecials :=
  MovingField.arithmeticSpecials (sum L) C rfl D.fullLie hc
    (hq.trans (T.endSubsystem_representation A.smooth z D.moving)) (list_arithmetic W hb ha h L hL)

end
end ZilberPink.Coordinates.PairDrop
