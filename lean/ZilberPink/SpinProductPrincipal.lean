import ZilberPink.SpinProductFull
import ZilberPink.SpinSweepProduct
import ZilberPink.SpinArithPrincipal

/-! Arithmetic special subvarieties on products of principal affine opens. -/

namespace ZilberPink.Coordinates.SpinProduct

open Fuchsian.SpinSquare.Dimension Fuchsian.SpinSquare.Product Set WeightedVariation
noncomputable section

variable {A B : ModelObj} {r s : ℕ} {V : Variation A.M r} {W : Variation B.M s}

variable {w : ℤ}

theorem FullTernary.pull_iso (hv : FullTernary V) (F : A.RegularIso B) :
    FullTernary (V.pullback F.inverse) := by
  let x := Classical.arbitrary B.X
  exact hv.pullback_of_finite_index F.inverse x
    (V.pullback_monodromy_relIndex F.inverse F.symm.covering F.symm.finite x)

open AffinePrincipal
variable {d k : ℕ} {p : PrimeChart.Pol d} {q : PrimeChart.Pol k} (hp : p ≠ 0) (hq : q ≠ 0)
    (ha : PrimeChart.ArithmeticProjection.Algebraic p) (hb : PrimeChart.ArithmeticProjection.Algebraic q)

include ha hb

theorem arithmetic_product (U : WeightedVariation ((obj p hp).product (obj q hq)).M w)
    (hu : FullTernary (A:=(obj p hp).product (obj q hq)) U.V) :
    U.V.ArithmeticSpecials (B:=(obj p hp).product (obj q hq)) := by
  let C := (obj p hp).product (obj q hq)
  let F := productIso p q hp hq
  let H := (model p).stableOverAlgebraics_segre (model q) (stable p ha hp) (stable q hb hq)
  let h := stable _ (SpinSweep.algebraic_product ha hb) (productPolynomial_ne_zero p q hp hq)
  have he : ∀ σ x, F.map (H.act σ x) = h.act σ (F.map x) := by
    intro σ x
    apply vec_injective (productPolynomial p q)
    rw [vec_act _ _ h]
    change vec _ (join p q (H.act σ x)) = σ ∘ vec _ (join p q x)
    rw [show H.act σ x = _ from (model p).act_segre (model q) _ _ σ x,vec_join,vec_join]
    change Fin.append (vec p ((stable p ha hp).act σ x.fst)) (vec q ((stable q hb hq).act σ x.snd)) = _
    rw [vec_act p hp,vec_act q hq]
    ext i
    induction i using Fin.addCases <;> simp
  obtain ⟨x,D,hd,hf⟩ := hu.pull_iso F
  have ht := (hd.arithmetic_specials (SpinSweep.algebraic_product ha hb) hf).pullback F.regular H h he
  change (pullback F.regular (pullback F.inverse U)).V.ArithmeticSpecials (B:=C) at ht
  rw [pullback_eq_of_comp F.regular F.inverse C.M.regular_id U
    (funext fun x => F.map.symm_apply_apply x)] at ht
  exact ht

theorem arithmetic_external (U : WeightedVariation (obj p hp).M w) (T : WeightedVariation (obj q hq).M w)
    (hu : FullTernary (A:=obj p hp) U.V) (ht : FullTernary (A:=obj q hq) T.V) :
    (U.V.productSum T.V (T.weight.trans U.weight.symm)).ArithmeticSpecials (B:=(obj p hp).product (obj q hq)) := by
  let J : WeightedVariation ((obj p hp).product (obj q hq)).M w :=
    ⟨_,U.V.productSum T.V (T.weight.trans U.weight.symm),T.weight⟩
  exact arithmetic_product hp hq ha hb J (hu.external ht (T.weight.trans U.weight.symm))

end
end ZilberPink.Coordinates.SpinProduct
