import ZilberPink.BKUHeckeField
import ZilberPink.BKUReturnProductPowers

/-!
# Arithmetic special subvarieties of sums with one-dimensional domains

The individual sources fill their domains and can have arbitrary
lattice rank. Arbitrary equivariant regular pullbacks are permitted.
-/

namespace ZilberPink.Coordinates.RankOneProducts

open Set WeightedVariation
noncomputable section
variable {A B : ModelObj} {w : ℤ}

def Origin (hb : B.M.StableOverAlgebraics) (U : WeightedVariation B.M w) : Prop :=
  ∃ (A : ModelObj) (ha : A.M.StableOverAlgebraics) (V : WeightedVariation A.M w),
    V.V.data.a (whole A.X) ≤ V.V.data.p (whole A.X) ∧
    V.V.data.a (whole A.X) ≤ 1 ∧ PairDrop.ArithmeticPullback V ha hb U

theorem Origin.source {hb : B.M.StableOverAlgebraics} {U : WeightedVariation B.M w} (h : Origin hb U) :
    Source hb U := by
  obtain ⟨A,ha,V,hp,hd,hV⟩ := h
  exact ⟨A,ha,V,V.V.arithmetic_specials_of_domain_le_one ha hd,hp,hd,hV⟩

theorem Origin.self (hb : B.M.StableOverAlgebraics) {U : WeightedVariation B.M w}
    (h : U.V.data.a (whole B.X) ≤ U.V.data.p (whole B.X) ∧ U.V.data.a (whole B.X) ≤ 1) : Origin hb U :=
  ⟨B,hb,U,h.1,h.2,id,B.M.regular_id,fun _ _ => rfl,rfl⟩

theorem Origin.pull {ha : A.M.StableOverAlgebraics} {hb : B.M.StableOverAlgebraics} {W : WeightedVariation B.M w}
    (h : Origin hb W) {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    (he : ∀ σ x, f (ha.act σ x) = hb.act σ (f x)) : Origin ha (pullback hf W) := by
  obtain ⟨C,hc,V,hp,hd,g,hg,hσ,rfl⟩ := h
  exact ⟨C,hc,V,hp,hd,g ∘ f,hg.comp hf,fun σ x => (congrArg g (he σ x)).trans (hσ σ _),rfl⟩

variable (hb : B.M.StableOverAlgebraics) (L : List (WeightedVariation B.M w))
    (hL : ∀ U ∈ L, Origin hb U)
    (hf : ∀ U ∈ L, U.V.data.a (whole B.X) ≤ U.V.data.p (whole B.X) ∧ U.V.data.a (whole B.X) ≤ 1)

include hL in
theorem origin_specials : (sum L).V.ArithmeticSpecials :=
  pullbacks_specials hb L fun U h => (hL U h).source

include hL in
theorem origin_square : PairDrop.SquareSpecials (sum L) :=
  square_sources hb L fun U h => (hL U h).source

include hL in
theorem origin_powers (D : ModelObj) (hd : D.M.StableOverAlgebraics) (n : ℕ) :
    (D.joint B (sum L) n).V.ArithmeticSpecials :=
  PairDrop.power_arithmetic _ hb (origin_square hb L hL) D hd n

include hb hf in
theorem filling_specials : (sum L).V.ArithmeticSpecials :=
  origin_specials hb L fun U h => Origin.self hb (hf U h)

include hb hf in
theorem filling_square : PairDrop.SquareSpecials (sum L) :=
  origin_square hb L fun U h => Origin.self hb (hf U h)

include hb hf in
theorem filling_powers (D : ModelObj) (hd : D.M.StableOverAlgebraics) (n : ℕ) :
    (D.joint B (sum L) n).V.ArithmeticSpecials :=
  PairDrop.power_arithmetic _ hb (filling_square hb L hf) D hd n

end
end ZilberPink.Coordinates.RankOneProducts
