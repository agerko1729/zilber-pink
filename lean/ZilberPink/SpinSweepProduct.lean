import ZilberPink.SpinSweepPrincipal
import ZilberPink.RationalPowerAction
import ZilberPink.GOTransport

/-! The arithmetic pair theorem also holds on products of principal opens. -/

namespace ZilberPink.Coordinates.SpinSweep

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ}

open AffinePrincipal
variable {A : ModelObj}

theorem Ternary.pull {U : WeightedVariation A.M 0} (hu : Ternary U)
    {f : B.X → A.X} (hf : B.M.RegularInCharts A.M f) (hd : DenseRange f) :
    Ternary (B:=B) (pullback hf U) := by
  refine ⟨hu.1,?_⟩
  change 0 < (U.V.pullback hf).data.p (whole B.X)
  rw [U.V.pullback_period hf A.smooth,hf.imageClosure_whole hd]
  exact hu.2

theorem TernaryPairs.of_iso (h : TernaryPairs B) (ha : A.M.StableOverAlgebraics)
    (hb : B.M.StableOverAlgebraics) (F : A.RegularIso B)
    (he : ∀ σ x, F.map (ha.act σ x) = hb.act σ (F.map x)) : TernaryPairs A := by
  intro U V hu hv
  have hi := h _ _ (hu.pull F.inverse F.map.symm.surjective.denseRange)
    (hv.pull F.inverse F.map.symm.surjective.denseRange)
  have ht := hi.pullback F.regular ha hb he
  change (pullback F.regular (pullback F.inverse (U.plus V))).V.ArithmeticSpecials at ht
  rw [pullback_eq_of_comp F.regular F.inverse A.M.regular_id (U.plus V)
    (funext fun x => F.map.symm_apply_apply x)] at ht
  exact ht

variable {d k : ℕ} {p : PrimeChart.Pol d} {q : PrimeChart.Pol k} (hp : p ≠ 0) (hq : q ≠ 0)
    (ha : PrimeChart.ArithmeticProjection.Algebraic p) (hb : PrimeChart.ArithmeticProjection.Algebraic q)

include ha hb

theorem algebraic_product : PrimeChart.ArithmeticProjection.Algebraic (productPolynomial p q) := by
  obtain ⟨P,hP⟩ := Chow.exists_algebraic_lift ha
  obtain ⟨Q,hQ⟩ := Chow.exists_algebraic_lift hb
  intro e
  simpa only [map_mul,MvPolynomial.map_rename,hP,hQ,productPolynomial] using
    Chow.algebraic_map (MvPolynomial.rename (Fin.castAdd k) P * MvPolynomial.rename (Fin.natAdd d) Q) e

theorem product : TernaryPairs ((obj p hp).product (obj q hq)) := by
  let F := productIso p q hp hq
  let H := (model p).stableOverAlgebraics_segre (model q) (stable p ha hp) (stable q hb hq)
  let h := stable _ (algebraic_product ha hb) (productPolynomial_ne_zero p q hp hq)
  apply (principal _ (algebraic_product ha hb)).of_iso H h F
  intro σ x
  apply vec_injective (productPolynomial p q)
  rw [vec_act _ _ h]
  change vec _ (join p q (H.act σ x)) = σ ∘ vec _ (join p q x)
  rw [show H.act σ x = _ from (model p).act_segre (model q) _ _ σ x,vec_join,vec_join]
  change Fin.append (vec p ((stable p ha hp).act σ x.fst)) (vec q ((stable q hb hq).act σ x.snd)) = _
  rw [vec_act p hp,vec_act q hq]
  ext i
  induction i using Fin.addCases <;> simp

end
end ZilberPink.Coordinates.SpinSweep
