import ZilberPink.AAWPeriod
import ZilberPink.ABDEstimates
import ZilberPink.GOCompactExtension
import ZilberPink.BFTransfer

/-!
# Restricting a compact stable comparison to a complex open

The Zariski open subset need not be stable under automorphisms
of the complex numbers. The prescribed variation extends on the
given compact model, so this requires no boundary estimate.
-/

namespace ZilberPink.Coordinates

open Set Topology

variable {B : ModelObj} {w : ℤ} {W : WeightedVariation B.M w}

theorem ModelObj.ProjectivePowerEstimates.domainConclusion_open (h : B.ProjectivePowerEstimates W)
    (hB : B.M.StableOverAlgebraics) (hk : B.M.ClassicallyCompact) {U : Set B.X} (ho : IsOpen U)
    [IrreducibleSpace U] (hs : (B.M.restrictOpen ho).Smooth)
    {z : U} {Γ : Subgroup (RationalChange W.r)} (hΓ : (W.V.restrictOpen ho).monodromyGroup z ≤ Γ)
    (hl : (W.V.restrictOpen ho).DomainLevel hs z Γ) :
    (W.V.restrictOpen ho).FiniteOptima ∧
      (W.V.restrictOpen ho).ChosenConclusion hΓ ((W.V.restrictOpen ho).hodgeSingular hΓ) := by
  have hi := B.M.sameCoordinates_restrictOpen ho
  have hf : (W.V.restrictOpen ho).FiniteOptima :=
    (h.finiteOptima hB hk).embedding hi.regular hi.isEmbedding hi.isLocallyClosed_range
  exact ⟨hf,(W.V.restrictOpen ho).domainConclusion_of_extension hs
    (W.V.hasCompactExtension_restrictOpen B.smooth hk ho) hΓ hl hf⟩

theorem FullLieArithmeticOn.compact_pullback (h : FullLieArithmeticOn (fun B => B.M.ClassicallyCompact))
    (S B : ModelObj) (hB : B.M.StableOverAlgebraics) (hk : B.M.ClassicallyCompact)
    {r : ℕ} (V : Variation B.M r) {f : S.X → B.X} (hf : S.M.RegularInCharts B.M f) :
    (V.pullback hf).FiniteOptima := by
  let W := V.asWeighted
  have hj := h.joint projectivePowersClosed_compact B hk hB W
  have he := S.finiteOptima_of_pullbacks B W [WeightedVariation.pullback hf W]
    (fun _ h => ⟨f,hf,(List.mem_singleton.mp h).symm⟩) hB hj
  rw [WeightedVariation.sum_singleton] at he
  exact he

theorem CompactFullLieEstimates.domainConclusion_extension (h : CompactFullLieEstimates)
    (S B : ModelObj) (hB : B.M.StableOverAlgebraics) (hk : B.M.ClassicallyCompact)
    {r : ℕ} (V : Variation B.M r) {f : S.X → B.X} (hf : S.M.RegularInCharts B.M f)
    (ho : IsOpen (range f)) (hi : IsEmbedding hf.onPoints)
    {z : S.X} {Γ : Subgroup (RationalChange r)} (hΓ : (V.pullback hf).monodromyGroup z ≤ Γ)
    (hl : (V.pullback hf).DomainLevel S.smooth z Γ) :
    (V.pullback hf).ChosenConclusion hΓ ((V.pullback hf).hodgeSingular hΓ) :=
  (V.pullback hf).domainConclusion_of_finiteOptima S.smooth hΓ
    (V.domainGeometry_open hf B.smooth ho hi hk S.smooth hΓ hl) (h.arithmetic.compact_pullback S B hB hk V hf)

end ZilberPink.Coordinates
