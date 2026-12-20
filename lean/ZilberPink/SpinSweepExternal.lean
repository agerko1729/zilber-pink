import ZilberPink.SpinSweepProduct
import ZilberPink.PairDropPowers

/-! Pairs can come from different principal opens, with equivariant regular pullback maps. -/

namespace ZilberPink.Coordinates.SpinSweep

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ}

open AffinePrincipal Function
variable {A : ModelObj}

theorem TernaryPairs.external (h : TernaryPairs (A.product B))
    (U : WeightedVariation A.M w) (V : WeightedVariation B.M w)
    (hu : U.r ≤ 3 ∧ 0 < U.V.data.p (whole A.X)) (hv : V.r ≤ 3 ∧ 0 < V.V.data.p (whole B.X)) :
    (U.V.productSum V.V (V.weight.trans U.weight.symm)).ArithmeticSpecials (B:=A.product B) := by
  let f := A.M.regular_fst B.M
  let g := A.M.regular_snd B.M
  have hf : Surjective (fun x : (A.product B).X => x.fst) := fun x => ⟨⟨x,Classical.arbitrary _⟩,rfl⟩
  have hg : Surjective (fun x : (A.product B).X => x.snd) := fun x => ⟨⟨Classical.arbitrary _,x⟩,rfl⟩
  have ha : 0 < (U.V.pullback f).data.p (whole (A.product B).X) := by
    rw [U.V.pullback_period f A.smooth,show f.imageClosure (whole (A.product B).X) = whole A.X from f.imageClosure_whole hf.denseRange]
    exact hu.2
  have hb : 0 < (V.V.pullback g).data.p (whole (A.product B).X) := by
    rw [V.V.pullback_period g B.smooth,show g.imageClosure (whole (A.product B).X) = whole B.X from g.imageClosure_whole hg.denseRange]
    exact hv.2
  obtain ⟨W,hW,h₁⟩ := ternary_of_low_rank (B:=A.product B) (pullback f U) hu.1 ha
  obtain ⟨D,hD,h₂⟩ := ternary_of_low_rank (B:=A.product B) (pullback g V) hv.1 hb
  exact (h₂.plus h₁).specials (h D W hD hW)

def ArithmeticSource (hb : B.M.StableOverAlgebraics) (U : WeightedVariation B.M w) : Prop :=
  ∃ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0) (ha : PrimeChart.ArithmeticProjection.Algebraic p)
    (V : WeightedVariation (obj p hp).M w),
    (V.r ≤ 3 ∧ 0 < V.V.data.p (whole (obj p hp).X)) ∧ PairDrop.ArithmeticPullback V (stable p ha hp) hb U

variable {hb : B.M.StableOverAlgebraics}

theorem ArithmeticSource.pair {U V : WeightedVariation B.M w}
    (hu : ArithmeticSource hb U) (hv : ArithmeticSource hb V) : (U.plus V).V.ArithmeticSpecials := by
  obtain ⟨d,p,hp,h₁,W,hW,f,hf,he,rfl⟩ := hu
  obtain ⟨k,q,hq,h₂,D,hD,g,hg,ht,rfl⟩ := hv
  let A := obj q hq
  let C := obj p hp
  have hm := (product hq hp h₂ h₁).external D W hD hW
  have hk : B.M.RegularInCharts (A.product C).M (fun x => ⟨g x,f x⟩) := hg.segreMk hf
  have hs : (A.product C).M.StableOverAlgebraics :=
    A.M.stableOverAlgebraics_segre C.M (stable q h₂ hq) (stable p h₁ hp)
  have hσ (σ : ArithmeticAut) (x : B.X) :
      (⟨g (hb.act σ x),f (hb.act σ x)⟩ : (A.product C).X) = hs.act σ ⟨g x,f x⟩ :=
    (ProjectiveModel.Product.ext (ht σ x) (he σ x)).trans (A.M.act_segre C.M _ _ σ ⟨g x,f x⟩).symm
  exact hm.pullback hk hb hs hσ

theorem pullbacks_specials (hb : B.M.StableOverAlgebraics) (L : List (WeightedVariation B.M w))
    (h : ∀ U ∈ L, ArithmeticSource hb U) : (sum L).V.ArithmeticSpecials :=
  (PairDrop.arithmetic_iff hb L).mpr fun U hu V hv => (h U hu).pair (h V hv)

end
end ZilberPink.Coordinates.SpinSweep
