import ZilberPink.SurjectiveLift
import ZilberPink.DenseOptima
import ZilberPink.SpreadRetraction
import ZilberPink.JointDominance

/-!
# Surjective descent of finiteness for all closed inputs

The dimensions of the fibers of the surjection may vary.
Multisections on dense opens of the test varieties reduce
descent to finite fibers, where dimensions are preserved.
-/

namespace ZilberPink.Coordinates.Variation

open Set Function ProjectiveModel

variable {A B C : ModelObj} {r : ℕ} (V : Variation A.M r)
    {f : B.X → A.X} (hf : B.M.RegularInCharts A.M f)

theorem finiteOptima_iff_surjective (hs : Surjective f) : V.FiniteOptima ↔ (V.pullback hf).FiniteOptima := by
  refine ⟨fun h => h.regular_pullback hf A.smooth,fun h => ?_⟩
  apply V.finiteOptima_of_dense_covers
  intro T g hg
  obtain ⟨P,D,u,v,hu,hv,_,ho,hh,he⟩ := hf.exists_finite_open_lift hg hs
  refine ⟨P,D,v,hv,ho,hh,?_⟩
  have ht : (V.pullback hf).pullback hu = ((V.pullback hg).pullback P.regular).pullback hv :=
    V.pullback_comp_eq hf hu (hg.comp (P.regular.comp hv)) he
  exact ht ▸ h.regular_pullback hu B.smooth

theorem finiteOptima_of_surjective_hodgeLifts (hs : Surjective f)
    {g : B.X → C.X} (hg : B.M.RegularInCharts C.M g) (hl : hg.HasHodgeLifts)
    (hc : C.M.StableOverAlgebraics) {z : B.X} (hz : (V.pullback hf).FiniteKernelImage hg z)
    (ha : ∀ W : WeightedVariation C.M 0, C.ArithmeticJointFinite W) : V.FiniteOptima :=
  (V.finiteOptima_iff_surjective hf hs).mpr (hl.finiteOptima hc hz ha)

theorem finiteOptima_of_stable_surjective (hs : Surjective f) (hb : B.M.StableOverAlgebraics)
    (hp : B.ArithmeticPowerFinite (⟨_,V.pullback hf,rfl⟩ : WeightedVariation B.M V.weight)) : V.FiniteOptima :=
  (V.finiteOptima_iff_surjective hf hs).mpr
    (B.finiteOptima_of_arithmetic_powers (⟨r,V.pullback hf,rfl⟩ : WeightedVariation B.M V.weight) hb hp)

end ZilberPink.Coordinates.Variation
