import ZilberPink.BKUReturnProductRank
import ZilberPink.BKUReturnProductDivisor
import ZilberPink.BKUCrossArithmetic
import ZilberPink.SpinSweepDivisors
import ZilberPink.SPArithmetic

/-!
# Arithmetic special subvarieties of products of small domains

In codimension at least two the joint orbit rank vanishes, so
projection to the two summands suffices. Divisors dominating both
factors descend by the product monodromy argument. On the other
divisors the orbit dimensions add.
-/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section
variable {A B : ModelObj} {r s : ℕ} (V : Variation A.M r) (W : Variation B.M s) (hw : W.weight = V.weight)
    (ha : A.M.StableOverAlgebraics) (hb : B.M.StableOverAlgebraics)
    (hV : V.ArithmeticSpecials) (hW : W.ArithmeticSpecials)

include ha hb hV hW in
theorem productSpecials_of_small (pa : V.OrbitFromMonodromy) (pb : W.OrbitFromMonodromy)
    (hd : V.data.a (whole A.X) + W.data.a (whole B.X) ≤ 2) :
    (V.productSum W hw).ArithmeticSpecials (B := A.product B) := by
  let f := A.M.regular_fst B.M
  let g := A.M.regular_snd B.M
  let C := A.product B
  let U : WeightedVariation C.M V.weight := ⟨r,V.pullback f,rfl⟩
  let T : WeightedVariation C.M V.weight := ⟨s,W.pullback g,hw⟩
  have hc : C.M.StableOverAlgebraics := A.M.stableOverAlgebraics_segre B.M ha hb
  have hf : U.V.ArithmeticSpecials := hV.pullback f hc ha
    (fun σ x => congrArg ProjectiveModel.Product.fst (A.M.act_segre B.M ha hb σ x))
  have hg : T.V.ArithmeticSpecials := hW.pullback g hc hb
    (fun σ x => congrArg ProjectiveModel.Product.snd (A.M.act_segre B.M ha hb σ x))
  have hu : (T.plus U).V.data.a (whole C.X) ≤ 2 :=
    (V.productSum_domain_le W hw _).trans
      ((add_le_add (V.domain_mono (le_whole _)) (W.domain_mono (le_whole _))).trans hd)
  apply SpinSweep.pair_of_divisors hc T U hg hf hu
  intro Y hY hy
  let J : Variation C.M (s + r) := V.productSum W hw
  have hm : Y ∈ J.pathSpecial := by rw [J.pathSpecial_eq_smooth C.smooth]; exact hY
  have he : J.data.a (hc.envelope Y) ≤ V.data.a (f.imageClosure Y) + W.data.a (g.imageClosure Y) := by
    have hh : J.data.a (hc.envelope Y) ≤ T.V.data.a (hc.envelope Y) + U.V.data.a (hc.envelope Y) :=
      T.V.directSum_domain_le U.V hw _
    rw [hg.domain_envelope hc,hf.domain_envelope hc] at hh
    exact hh.trans_eq ((congrArg₂ (· + ·) (W.pullback_ranks g B.smooth Y).2
      (V.pullback_ranks f A.smooth Y).2).trans (add_comm _ _))
  rcases RankOneProducts.classify_divisor (A := A) (B := B) hy.ge with ⟨h₁,h₂⟩ | ⟨Z,rfl⟩ | ⟨Z,rfl⟩
  · exact V.product_special_defined W hw hc h₁ h₂ hm
  · apply (J.pathSpecial_defined_iff_envelope hc hm).mpr
    apply le_antisymm _ (J.domain_mono (hc.le_envelope _))
    rw [product_image_fst,product_image_snd] at he
    exact he.trans_eq (V.productSum_domain_left W hw pb Z).symm
  apply (J.pathSpecial_defined_iff_envelope hc hm).mpr
  apply le_antisymm _ (J.domain_mono (hc.le_envelope _))
  rw [product_image_fst,product_image_snd] at he
  exact he.trans_eq (V.productSum_domain_right W hw pa Z).symm

include ha hb hV hW in
theorem productSpecials_of_one (pa : V.data.a (whole A.X) ≤ V.data.p (whole A.X))
    (pb : W.data.a (whole B.X) ≤ W.data.p (whole B.X))
    (da : V.data.a (whole A.X) ≤ 1) (db : W.data.a (whole B.X) ≤ 1) :
    (V.productSum W hw).ArithmeticSpecials (B := A.product B) :=
  V.productSpecials_of_small W hw ha hb hV hW (V.orbitFromMonodromy_of_filling pa)
    (W.orbitFromMonodromy_of_filling pb) (add_le_add da db)

end
end ZilberPink.Coordinates.Variation
