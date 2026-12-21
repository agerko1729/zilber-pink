import ZilberPink.BKUReturnProduct
import ZilberPink.PairDropPowers

/-!
# Lists of variations with small individual domains

The sources of the factors may differ. Equivariant regular maps
need not be dominant. The orbit and period dimension conditions
apply on the original source of each factor.
-/

namespace ZilberPink.Coordinates.RankOneProducts

open Set WeightedVariation
noncomputable section
variable {A B : ModelObj} {w : ℤ}

def Source (hb : B.M.StableOverAlgebraics) (U : WeightedVariation B.M w) : Prop :=
  ∃ (A : ModelObj) (ha : A.M.StableOverAlgebraics) (V : WeightedVariation A.M w),
    V.V.ArithmeticSpecials ∧ V.V.data.a (whole A.X) ≤ V.V.data.p (whole A.X) ∧
    V.V.data.a (whole A.X) ≤ 1 ∧ PairDrop.ArithmeticPullback V ha hb U

variable {ha : A.M.StableOverAlgebraics} {hb : B.M.StableOverAlgebraics}

theorem Source.self (hb : B.M.StableOverAlgebraics) {U : WeightedVariation B.M w}
    (h : U.V.ArithmeticSpecials ∧ U.V.data.a (whole B.X) ≤ U.V.data.p (whole B.X) ∧
      U.V.data.a (whole B.X) ≤ 1) : Source hb U :=
  ⟨B,hb,U,h.1,h.2.1,h.2.2,id,B.M.regular_id,fun _ _ => rfl,rfl⟩

theorem Source.pull {W : WeightedVariation B.M w} (h : Source hb W)
    {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) (he : ∀ σ x, f (ha.act σ x) = hb.act σ (f x)) :
    Source ha (pullback hf W) := by
  obtain ⟨C,hc,V,hV,hp,hd,g,hg,hσ,rfl⟩ := h
  exact ⟨C,hc,V,hV,hp,hd,g ∘ f,hg.comp hf,fun σ x => (congrArg g (he σ x)).trans (hσ σ _),rfl⟩

theorem Source.pair {U V : WeightedVariation B.M w}
    (hu : Source hb U) (hv : Source hb V) : (U.plus V).V.ArithmeticSpecials := by
  obtain ⟨C,hc,W,hW,pc,dc,f,hf,he,rfl⟩ := hu
  obtain ⟨D,hd,T,hT,pd,dd,g,hg,ht,rfl⟩ := hv
  have hm := T.V.productSpecials_of_one W.V (W.weight.trans T.weight.symm) hd hc hT hW pd pc dd dc
  have hk : B.M.RegularInCharts (D.product C).M (fun x => ⟨g x,f x⟩) := hg.segreMk hf
  have hs : (D.product C).M.StableOverAlgebraics := D.M.stableOverAlgebraics_segre C.M hd hc
  have hσ (σ : ArithmeticAut) (x : B.X) :
      (⟨g (hb.act σ x),f (hb.act σ x)⟩ : (D.product C).X) = hs.act σ ⟨g x,f x⟩ :=
    (ProjectiveModel.Product.ext (ht σ x) (he σ x)).trans (D.M.act_segre C.M hd hc σ ⟨g x,f x⟩).symm
  exact hm.pullback hk hb hs hσ

theorem pullbacks_specials (hb : B.M.StableOverAlgebraics) (L : List (WeightedVariation B.M w))
    (h : ∀ U ∈ L, Source hb U) : (sum L).V.ArithmeticSpecials :=
  (PairDrop.arithmetic_iff hb L).mpr fun U hu V hv => (h U hu).pair (h V hv)

theorem list_specials (hb : B.M.StableOverAlgebraics) (L : List (WeightedVariation B.M w))
    (h : ∀ U ∈ L, U.V.ArithmeticSpecials ∧ U.V.data.a (whole B.X) ≤ U.V.data.p (whole B.X) ∧
      U.V.data.a (whole B.X) ≤ 1) : (sum L).V.ArithmeticSpecials :=
  pullbacks_specials hb L fun U hu => Source.self hb (h U hu)

end
end ZilberPink.Coordinates.RankOneProducts
