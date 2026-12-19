import ZilberPink.StalkVariationGlue

/-!
# Recovery of the marked sheaf and of the intrinsic filtered fibers
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

namespace SheafVariation

variable (D : SheafVariation M r)

def toStalk : StalkVariation M r where
  lattice := D.lattice
  frames := D.frames
  label := D.label
  weight := D.weight
  F := D.stalkSteps
  form := D.form
  Q := D.Q
  flat _ _ := D.chartForm
  pure i x hi := ⟨D.H i x,D.polarized i x hi,fun p => (D.chartStep_eq hi p).symm⟩
  horizontal x := by
    obtain ⟨d,P,hp⟩ := D.sections x
    refine ⟨d,P,(horizontalSteps_iff.mpr hp).congr ?_⟩
    have hx : x ∈ D.patch x := D.frames.covers _
    filter_upwards [P.plot.eventually_of_near (P.center.symm ▸ D.openPatch hx)] with t ht
    have hl : P.g t ∈ D.patch x := by simpa only [P.center] using ht
    exact funext fun p => (D.chartStep_eq hl p).symm

theorem splits_toStalk : D.toStalk.Splits D.H :=
  fun i x hi => ⟨D.polarized i x hi,fun p => (D.chartStep_eq hi p).symm⟩

theorem toStalk_charts : D.toStalk.charts D.splits_toStalk = D := rfl

end SheafVariation

namespace StalkVariation

variable (D : StalkVariation M r) {H : X → X → Mat r} (h : D.Splits H)

theorem steps_recovered : (D.charts h).stalkSteps = D.F := by
  funext x p
  have hi := D.frames.covers x
  have he := (h (M.value x) (M.value x) hi).2 p
  change step D.label (H (M.value x) (M.value x)) p = D.frames.chartStep D.F x x p at he
  rw [D.frames.chartStep_eq D.F hi] at he
  apply SetLike.coe_injective
  change ((D.frames.marking x).complexCoordinates hi) ⁻¹' step D.label (H (M.value x) (M.value x)) p = _
  rw [he,preimage_image_eq _ ((D.frames.marking x).complexCoordinates hi).injective]
  rfl

theorem form_recovered : (D.charts h).form = D.form :=
  funext fun x => funext fun u => funext fun v => D.flat (M.value x) (M.value x) (D.frames.covers x) u v

end StalkVariation
end
end ZilberPink.Coordinates
