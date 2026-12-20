import ZilberPink.ComparisonClosureBound
import ZilberPink.ComparisonLatticeBases
import ZilberPink.MTPullbackRanks

/-!
# Height comparison under regular pullback

It suffices that passage to the arithmetic envelope of each
image preserve the generic group dimension. Equivariant maps
satisfy this condition because their images already descend.
-/

namespace ZilberPink.Coordinates

open Set
noncomputable section

variable {A B : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    (ha : A.M.StableOverAlgebraics) (hb : B.M.StableOverAlgebraics)

include ha in
theorem ModelObj.envelope_image_chartCost :
    ∃ e : ℕ, ∀ Z : Subvariety A.X, Chow.DefinedOverAlgebraics A.M.chow (Z : Set A.X) →
      2+B.M.chartCost (hb.envelope (hf.imageClosure Z)) ≤ (2+A.M.chartCost Z)^e := by
  obtain ⟨d,hd⟩ := ModelObj.envelope_image_chartBounded hf ha hb
  refine ⟨3+d,fun Z hZ => ?_⟩
  have h := (B.M.chartCost_le_iff (hb.envelope_defined _) _).mpr
    (hd _ Z ((A.M.chartCost_le_iff hZ _).mp le_rfl))
  have hp : 1 ≤ (2+A.M.chartCost Z)^d := one_le_pow₀ (by omega)
  exact (show 2+B.M.chartCost (hb.envelope (hf.imageClosure Z)) ≤ 3*(2+A.M.chartCost Z)^d by omega).trans
    (IntegralImages.mul_pow_le (by omega) 3 d)

namespace Variation.HasHeightComparison

variable {r : ℕ} {V : Variation B.M r} (h : V.HasHeightComparison)
include ha hb h

theorem pullback_of_generic (hg : ∀ Z : Subvariety A.X, Chow.DefinedOverAlgebraics A.M.chow (Z : Set A.X) →
    V.data.g (hb.envelope (hf.imageClosure Z)) = V.data.g (hf.imageClosure Z)) : (V.pullback hf).HasHeightComparison := by
  let z := Classical.arbitrary A.X
  obtain ⟨d,hd⟩ := ModelObj.envelope_image_chartCost hf ha hb
  obtain ⟨N,hN⟩ := (V.hasHeightComparison_iff_all_bases B.smooth (f z)).mp h
  apply ((V.pullback hf).hasHeightComparison_iff_all_bases A.smooth z).mpr
  refine ⟨fun m k => d * N m k,fun Z hZ x hx hm => ?_⟩
  let Y := hb.envelope (hf.imageClosure Z)
  have hY : f x ∈ (Y : Set B.X) := hb.le_envelope _ (subset_closure (mem_image_of_mem f hx))
  have hx' : V.dimPointLie (f x) = V.data.g Y := by
    rw [← V.pullback_dimPointLie hf,hm,(V.pullback_ranks hf B.smooth Z).1,← hg Z hZ]
  have h' := hN Y (hb.envelope_defined _) (f x) hY hx'
  change V.MarkedBasisBound (V.Q (f z)) (f x) _
  apply h'.mono
  intro m k
  dsimp only
  rw [pow_mul]
  exact Nat.pow_le_pow_left (hd Z hZ) _

theorem pullback_of_defined (he : ∀ Z : Subvariety A.X, Chow.DefinedOverAlgebraics A.M.chow (Z : Set A.X) →
    Chow.DefinedOverAlgebraics B.M.chow (hf.imageClosure Z : Set B.X)) : (V.pullback hf).HasHeightComparison := by
  apply h.pullback_of_generic hf ha hb
  intro Z hZ
  rw [(hb.envelope_eq_iff _).mpr (he Z hZ)]

theorem pullback_equivariant (he : ∀ σ x, f (ha.act σ x) = hb.act σ (f x)) : (V.pullback hf).HasHeightComparison :=
  h.pullback_of_defined hf ha hb (fun _ hz => hf.imageClosure_defined ha hb he hz)

end Variation.HasHeightComparison
end
end ZilberPink.Coordinates
