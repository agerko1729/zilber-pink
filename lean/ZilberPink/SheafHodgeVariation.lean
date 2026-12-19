import ZilberPink.SheafHodgeCharts

/-!
# The plot condition follows from a single test of section germs at each point
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

namespace SheafVariation

variable (D : SheafVariation M r)

theorem horizontal {d : ℕ} {i : X} {f : Vec d → X} (hf : M.Plot f) (hi : f 0 ∈ D.patch i) :
    ∃ B, HorizontalFrame D.label (D.H i ∘ f) B := by
  let j := f 0
  have hj : f 0 ∈ D.patch j := D.frames.covers _
  obtain ⟨A,hA⟩ := D.preferred hf
  let e := D.transition hi hj
  refine ⟨_,hA.of_change e.l (Matrix.det_ne_zero_of_left_inverse e.vl) ?_⟩
  filter_upwards [hf.eventually_of_near (D.openPatch hi),hf.eventually_of_near (D.openPatch hj),
    hf.eventually_of_near (D.near_change hi hj)] with t hti htj hc l
  have hm : ∀ p, e.l.mulVec '' piece D.label (D.H j (f t)) p = piece D.label (D.H i (f t)) p := by
    intro p
    have he : e.l = (D.change i j (f t)).map (Int.castRingHom ℂ) := by rw [hc]; rfl
    rw [he]
    exact D.compatibility i j (f t) hti htj p
  exact e.step_image (D.polarized j _ htj).basis (D.polarized i _ hti).basis hm l

def variation : Variation M r where
  weight := D.weight
  label := D.label
  patch := D.patch
  covers x := D.frames.covers (M.point x)
  openPatch _ _ := D.openPatch
  change := D.change
  id_change _ _ := D.id_change
  cocycle _ _ _ _ := D.cocycle
  locallyConstant _ _ _ := D.near_change
  Q := D.Q
  H := D.H
  polarized := D.polarized
  isometry := D.isometry
  compatibility := D.compatibility
  transversality _ _ _ hf h := D.horizontal hf h.self_of_nhds

end SheafVariation
end
end ZilberPink.Coordinates
