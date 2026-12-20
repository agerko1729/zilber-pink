import ZilberPink.SpinProductPrincipal
import ZilberPink.PairDropFiniteness

/-! Arithmetic special subvarieties for sums of systems pulled back from full systems with rational ternary factors. -/

namespace ZilberPink.Coordinates.SpinProduct

open Fuchsian.SpinSquare.Dimension Fuchsian.SpinSquare.Product Set WeightedVariation
noncomputable section

open AffinePrincipal
variable {A B : ModelObj} {w : ℤ}

def ArithmeticSource (hb : B.M.StableOverAlgebraics) (U : WeightedVariation B.M w) : Prop :=
  ∃ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0) (ha : PrimeChart.ArithmeticProjection.Algebraic p)
    (V : WeightedVariation (obj p hp).M w),
    FullTernary (A:=obj p hp) V.V ∧ PairDrop.ArithmeticPullback V (stable p ha hp) hb U

variable {hb : B.M.StableOverAlgebraics}

theorem ArithmeticSource.pair {U V : WeightedVariation B.M w}
    (hu : ArithmeticSource hb U) (hv : ArithmeticSource hb V) : (U.plus V).V.ArithmeticSpecials := by
  obtain ⟨d,p,hp,h₁,W,hW,f,hf,he,rfl⟩ := hu
  obtain ⟨k,q,hq,h₂,D,hD,g,hg,ht,rfl⟩ := hv
  let A := obj q hq
  let C := obj p hp
  have hm := arithmetic_external hq hp h₂ h₁ D W hD hW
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

variable {ha : A.M.StableOverAlgebraics}

theorem ArithmeticSource.pull {W : WeightedVariation B.M w} (h : ArithmeticSource hb W)
    {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) (he : ∀ σ x, f (ha.act σ x) = hb.act σ (f x)) :
    ArithmeticSource ha (pullback hf W) := by
  obtain ⟨d,p,hp,h₁,U,hU,g,hg,h₂,rfl⟩ := h
  exact ⟨d,p,hp,h₁,U,hU,g ∘ f,hg.comp hf,fun σ x => (congrArg g (he σ x)).trans (h₂ σ _),rfl⟩

theorem square_sources (hb : B.M.StableOverAlgebraics) (L : List (WeightedVariation B.M w))
    (hL : ∀ U ∈ L, ArithmeticSource hb U) : PairDrop.SquareSpecials (sum L) := by
  let X := B.product B
  let hx : X.M.StableOverAlgebraics := B.M.stableOverAlgebraics_segre B.M hb hb
  let f := B.M.regular_fst B.M
  let g := B.M.regular_snd B.M
  let K : List (WeightedVariation X.M w) := L.map (pullback g)
  let J : List (WeightedVariation X.M w) := L.map (pullback f)
  have hK : ∀ U ∈ K ++ J, ArithmeticSource hx U := by
    intro U hU
    rcases List.mem_append.mp hU with hl | hr
    · obtain ⟨V,hV,rfl⟩ := List.mem_map.mp hl
      exact (hL V hV).pull g (fun σ x => congrArg ProjectiveModel.Product.snd (B.M.act_segre B.M hb hb σ x))
    obtain ⟨V,hV,rfl⟩ := List.mem_map.mp hr
    exact (hL V hV).pull f (fun σ x => congrArg ProjectiveModel.Product.fst (B.M.act_segre B.M hb hb σ x))
  have ht := pullbacks_specials hx (K++J) hK
  have hm : (sum (K++J)).V.LocalHodgeRepresentation ((pullback g (sum L)).plus (pullback f (sum L))).V := by
    rw [pullback_sum,pullback_sum]
    exact representation_pair (quotient_of_sublist (List.sublist_append_left K J)).representation
      (quotient_of_sublist (List.sublist_append_right K J)).representation
  exact ht.representation hm

variable {d : ℕ} {p : PrimeChart.Pol d} (hp : p ≠ 0) (h : PrimeChart.ArithmeticProjection.Algebraic p)
    (L : List (WeightedVariation (obj p hp).M w))
    (hl : ∀ U ∈ L, FullTernary (A:=obj p hp) U.V)

include h in
theorem principal_pair {U T : WeightedVariation (obj p hp).M w}
    (hu : FullTernary (A:=obj p hp) U.V) (ht : FullTernary (A:=obj p hp) T.V) :
    (U.plus T).V.ArithmeticSpecials (B:=obj p hp) :=
  ArithmeticSource.pair (hb:=stable p h hp)
    ⟨d,p,hp,h,U,hu,id,(obj p hp).M.regular_id,fun _ _ => rfl,rfl⟩
    ⟨d,p,hp,h,T,ht,id,(obj p hp).M.regular_id,fun _ _ => rfl,rfl⟩

include h hl

theorem principal_list : (sum L).V.ArithmeticSpecials (B:=obj p hp) :=
  (PairDrop.arithmetic_iff (stable p h hp) L).mpr fun U hu T ht => principal_pair hp h (hl U hu) (hl T ht)

theorem principal_square : PairDrop.SquareSpecials (sum L) :=
  square_sources (stable p h hp) L (fun U hU => ⟨d,p,hp,h,U,hl U hU,id,(obj p hp).M.regular_id,fun _ _ => rfl,rfl⟩)

theorem principal_powers (C : ModelObj) (hc : C.M.StableOverAlgebraics) (k : ℕ) :
    (C.joint (obj p hp) (sum L) k).V.ArithmeticSpecials :=
  PairDrop.power_arithmetic _ (stable p h hp) (principal_square hp h L hl) C hc k

end
end ZilberPink.Coordinates.SpinProduct
