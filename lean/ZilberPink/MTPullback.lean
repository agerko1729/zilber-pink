import ZilberPink.ChosenModel
import ZilberPink.RegularMaxima

/-!
# Pullback in the markings at the image points
-/

namespace ZilberPink.Coordinates

open Set
open scoped Topology

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m r : ℕ}
  {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : T → X}

namespace ProjectiveModel

theorem HolomorphicInCharts.preimage_near (hf : N.HolomorphicInCharts M f)
    {P : X → Prop} {y : T} (h : M.Near (f y) P) : N.Near y (fun t => P (f t)) := by
  obtain ⟨i, j, F, hi, ha, hn⟩ := hf y
  obtain ⟨U, hU, he⟩ := h.in_chart hn.self.1
  rw [hn.self.2] at hU
  have ht : N.Near y (fun t => F (N.chart i t) ∈ U) :=
    ⟨i, hi, _, ha.continuousAt hU, fun _ _ ht => ht⟩
  exact (hn.and ht).mono fun t hh => he (f t) hh.1.1 (hh.1.2.symm ▸ hh.2)

theorem RegularInCharts.preimage_near (hf : N.RegularInCharts M f)
    {P : X → Prop} {y : T} (h : M.Near (f y) P) : N.Near y (fun t => P (f t)) :=
  hf.holomorphicInCharts.preimage_near h

/-- The irreducible Zariski closure of the image. -/
def RegularInCharts.imageClosure (hf : N.RegularInCharts M f) (Y : Subvariety T) :
    Subvariety X :=
  ⟨closure (f '' (Y : Set T)), (Y.isIrreducible.image f hf.continuous.continuousOn).closure,
    isClosed_closure⟩

end ProjectiveModel

namespace Variation

variable (V : Variation M r) (hf : N.RegularInCharts M f)

/-- The fiber at each point is marked using the given marking at its image. -/
def pullback : Variation N r where
  weight := V.weight
  label := V.label
  patch i := f ⁻¹' V.patch (f i)
  covers i := V.covers (f i)
  openPatch i y h := hf.preimage_near (V.openPatch (f i) (f y) h)
  change i j y := V.change (f i) (f j) (f y)
  id_change i y := V.id_change (f i) (f y)
  cocycle i j l y := V.cocycle (f i) (f j) (f l) (f y)
  locallyConstant i j y hi hj := hf.preimage_near (V.locallyConstant (f i) (f j) (f y) hi hj)
  Q i := V.Q (f i)
  H i y := V.H (f i) (f y)
  polarized i y := V.polarized (f i) (f y)
  isometry i j y := V.isometry (f i) (f j) (f y)
  compatibility i j y := V.compatibility (f i) (f j) (f y)
  transversality i d g hg := V.transversality (f i) d (f ∘ g) (hf.preservesPlots hg)

@[simp] theorem pullback_dimPointLie (y : T) :
    (V.pullback hf).dimPointLie y = V.dimPointLie (f y) := rfl

@[simp] theorem pullback_pointOrbitRank (y : T) :
    (V.pullback hf).pointOrbitRank y = V.pointOrbitRank (f y) := rfl

variable [IrreducibleSpace X] [IrreducibleSpace T]

/-- A single nonempty relatively open piece of the image suffices to
recover both maxima on its closure. -/
theorem pullback_ranks_of_near (hs : M.Smooth) {Y : Subvariety T} {Z : Subvariety X}
    (hsub : f '' (Y : Set T) ⊆ (Z : Set X)) {x : X} (hx : x ∈ (Z : Set X))
    (hn : M.Near x (fun z => z ∈ (Z : Set X) → z ∈ f '' (Y : Set T))) :
    (V.pullback hf).data.g Y = V.data.g Z ∧ (V.pullback hf).data.a Y = V.data.a Z := by
  obtain ⟨z, hz, hp, hg, ha⟩ := V.exists_maxima_near hs hx hn
  obtain ⟨y, hy, rfl⟩ := hp hz
  let W := V.pullback hf
  constructor
  · refine le_antisymm ?_ ((W.group_isGreatest Y).2 ⟨y, hy, hg⟩)
    obtain ⟨t, ht, he⟩ := (W.group_isGreatest Y).1
    exact (V.group_isGreatest Z).2 ⟨f t, hsub ⟨t, ht, rfl⟩, he⟩
  · refine le_antisymm ?_ ((W.domain_isGreatest Y).2 ⟨y, hy, ha⟩)
    obtain ⟨t, ht, he⟩ := (W.domain_isGreatest Y).1
    exact (V.domain_isGreatest Z).2 ⟨f t, hsub ⟨t, ht, rfl⟩, he⟩

end Variation
end ZilberPink.Coordinates
