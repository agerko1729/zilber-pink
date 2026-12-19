import ZilberPink.AAIMarking
import ZilberPink.AAIPolarized
import ZilberPink.AAIFrame
import ZilberPink.AAIPermutation

/-!
# Direct image of an integral pure variation under a finite covering

The plot lifting condition ensures holomorphy and horizontality
in the several sheet markings. On overlaps these markings are
permuted and changed by the original integral transitions.
-/

namespace ZilberPink.Coordinates.DirectImage.Charts

open Set Function Filter
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m n q r : ℕ}
    {M : ProjectiveModel X m} {N : ProjectiveModel Y n} {f : X → Y}
    {h : M.RegularInCharts N f}

variable (C : Charts h q) (V : Variation M r)

noncomputable def push : Variation N (q*r) where
  weight := V.weight
  label := labels V.label q
  patch := C.patch V
  covers := C.covers V
  openPatch := C.openPatch V
  change := C.change V
  id_change := C.id_change V
  cocycle := C.cocycle V
  locallyConstant := C.locallyConstant V
  Q i := diag (fun a => V.Q (C.center i a))
  H i y := diag (fun a => V.H (C.center i a) (C.branch i a y))
  polarized i y hy := polarized_diag (fun a => V.polarized _ _ (hy.2 a))
  isometry i j y hi hj v u := by
    rw [change, blocks_map]
    apply isometry_blocks
    intro a t s
    exact V.isometry _ _ _ (hi.2 a) (C.shifted_mem V hj i a) t s
  compatibility i j y hi hj p := by
    rw [change, blocks_map]
    apply piece_blocks
    intro a
    simp only [entry, shift]
    exact V.compatibility _ _ _ (hi.2 a) (C.shifted_mem V hj i a) p
  transversality i d g hg hi := by
    have h₀ := hi.self_of_nhds
    have ha (a : Fin q) : M.Plot (C.branch i a ∘ g) := by
      apply C.lift_plot
      · exact (C.continuousAt_sheet h₀.1 a).comp_of_eq hg.continuousAt_point rfl
      simpa only [comp_def, proj] using hg
    have he (a : Fin q) := V.transversality (C.center i a) d (C.branch i a ∘ g)
      (ha a) (hi.mono fun _ ht => ht.2 a)
    choose B hB using he
    exact ⟨_, horizontal_diag hB⟩

end ZilberPink.Coordinates.DirectImage.Charts
