import ZilberPink.SpinSweepExternal
import ZilberPink.PairDropFiniteness

/-! The same fields of definition work on the external square and hence on all powers. -/

namespace ZilberPink.Coordinates.SpinSweep

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ}

open AffinePrincipal
variable {A : ModelObj} {ha : A.M.StableOverAlgebraics} {hb : B.M.StableOverAlgebraics}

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
    (hl : ∀ U ∈ L, U.r ≤ 3 ∧ 0 < U.V.data.p (whole (obj p hp).X))
include h hl

theorem principal_square : PairDrop.SquareSpecials (sum L) :=
  square_sources (stable p h hp) L (fun U hU => ⟨d,p,hp,h,U,hl U hU,id,(obj p hp).M.regular_id,fun _ _ => rfl,rfl⟩)

theorem principal_powers (A : ModelObj) (ha : A.M.StableOverAlgebraics) (k : ℕ) :
    (A.joint (obj p hp) (sum L) k).V.ArithmeticSpecials :=
  PairDrop.power_arithmetic _ (stable p h hp) (principal_square hp h L hl) A ha k

end
end ZilberPink.Coordinates.SpinSweep
