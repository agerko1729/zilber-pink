import ZilberPink.BKUReturnProductLists

/-!
# All powers of a joint system

As in SpinSweepSquare, pass from a list to its external
square by pulling the list back along both projections.
-/

namespace ZilberPink.Coordinates.RankOneProducts

open Set WeightedVariation
noncomputable section
variable {A B : ModelObj} {w : ℤ}

theorem external_sources (ha : A.M.StableOverAlgebraics) (hb : B.M.StableOverAlgebraics)
    (S : List (WeightedVariation A.M w)) (L : List (WeightedVariation B.M w))
    (hS : ∀ U ∈ S, Source ha U) (hL : ∀ U ∈ L, Source hb U) :
    ((sum S).V.productSum (sum L).V ((sum L).weight.trans (sum S).weight.symm)).ArithmeticSpecials
      (B := A.product B) := by
  let X := A.product B
  let hx : X.M.StableOverAlgebraics := A.M.stableOverAlgebraics_segre B.M ha hb
  let f := A.M.regular_fst B.M
  let g := A.M.regular_snd B.M
  let K : List (WeightedVariation X.M w) := L.map (pullback g)
  let J : List (WeightedVariation X.M w) := S.map (pullback f)
  have hK : ∀ U ∈ K ++ J, Source hx U := by
    intro U hU
    rcases List.mem_append.mp hU with hl | hr
    · obtain ⟨V,hV,rfl⟩ := List.mem_map.mp hl
      exact (hL V hV).pull g (fun σ x => congrArg ProjectiveModel.Product.snd (A.M.act_segre B.M ha hb σ x))
    obtain ⟨V,hV,rfl⟩ := List.mem_map.mp hr
    exact (hS V hV).pull f (fun σ x => congrArg ProjectiveModel.Product.fst (A.M.act_segre B.M ha hb σ x))
  have ht := pullbacks_specials hx (K ++ J) hK
  have hm : (sum (K ++ J)).V.LocalHodgeRepresentation ((pullback g (sum L)).plus (pullback f (sum S))).V := by
    rw [pullback_sum,pullback_sum]
    exact representation_pair (quotient_of_sublist (List.sublist_append_left K J)).representation
      (quotient_of_sublist (List.sublist_append_right K J)).representation
  exact ht.representation hm

theorem square_sources (hb : B.M.StableOverAlgebraics) (L : List (WeightedVariation B.M w))
    (hL : ∀ U ∈ L, Source hb U) : PairDrop.SquareSpecials (sum L) :=
  external_sources hb hb L L hL hL

theorem power_sources (hb : B.M.StableOverAlgebraics) (L : List (WeightedVariation B.M w))
    (hL : ∀ U ∈ L, Source hb U) (D : ModelObj) (hd : D.M.StableOverAlgebraics) (n : ℕ) :
    (D.joint B (sum L) n).V.ArithmeticSpecials :=
  PairDrop.power_arithmetic _ hb (square_sources hb L hL) D hd n

theorem list_square (hb : B.M.StableOverAlgebraics) (L : List (WeightedVariation B.M w))
    (hL : ∀ U ∈ L, U.V.ArithmeticSpecials ∧ U.V.data.a (whole B.X) ≤ U.V.data.p (whole B.X) ∧
      U.V.data.a (whole B.X) ≤ 1) : PairDrop.SquareSpecials (sum L) :=
  square_sources hb L fun U hU => Source.self hb (hL U hU)

theorem list_powers (hb : B.M.StableOverAlgebraics) (L : List (WeightedVariation B.M w))
    (hL : ∀ U ∈ L, U.V.ArithmeticSpecials ∧ U.V.data.a (whole B.X) ≤ U.V.data.p (whole B.X) ∧
      U.V.data.a (whole B.X) ≤ 1) (D : ModelObj) (hd : D.M.StableOverAlgebraics) (n : ℕ) :
    (D.joint B (sum L) n).V.ArithmeticSpecials :=
  PairDrop.power_arithmetic _ hb (list_square hb L hL) D hd n

end
end ZilberPink.Coordinates.RankOneProducts
