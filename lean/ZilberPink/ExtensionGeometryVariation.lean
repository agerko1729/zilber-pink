import ZilberPink.ExtensionGeometryChanges
import ZilberPink.ExtensionGeometryCompatibility

/-!
# Extension across an arbitrary algebraic boundary

A polarized integral variation on a nonempty Zariski open
of a smooth base extends exactly when its local monodromy
around the complement is trivial. No codimension condition
or normal crossings hypothesis enters this criterion.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {U : Set X} {ho : IsOpen U}

private theorem eq_of_fields (V W : Variation M r) (hw : V.weight = W.weight)
    (ha : V.label = W.label) (hp : V.patch = W.patch) (hc : V.change = W.change)
    (hq : V.Q = W.Q) (hf : V.H = W.H) : V = W := by
  cases V
  cases W
  cases hw
  cases ha
  cases hp
  cases hc
  cases hq
  cases hf
  rfl

theorem trivialLocalMonodromy_restrictOpen (V : Variation M r) (ho : IsOpen U) :
    (V.restrictOpen ho).TrivialLocalMonodromy := by
  intro x _
  refine ⟨V.patch x,V.openPatch x x (V.covers x),fun y γ hγ => ?_⟩
  let f := (M.sameCoordinates_restrictOpen ho).regular
  have hy : y.val ∈ V.patch x := by simpa using hγ 0
  change (V.pullback f).transportChange γ = _
  rw [V.pullback_transportChange f,V.transportChange_in (f.onPath γ) hγ hy hy]
  change V.transition (V.covers _) hy * V.transition hy (V.covers _) = 1
  rw [V.transition_mul,V.transition_self]

variable [IrreducibleSpace X] [Nonempty U] {V : Variation (M.restrictOpen ho) r}

namespace TrivialLocalMonodromy

variable (h : V.TrivialLocalMonodromy) (hs : M.Smooth)

noncomputable def extension : Variation M r where
  weight := V.weight
  label := V.label
  Q i := (h.mark hs i).Q
  H i := (h.mark hs i).splitting hs
  patch i := (h.mark hs i).W
  covers := h.covers hs
  openPatch i _ := (h.mark hs i).near
  change := h.change hs
  id_change i x hi := by
    apply cast_injective
    rw [h.cast_change hs hi hi,PunctureMark.overlap_self _ hs hi]
    simp
  cocycle i j k x hi hj hk := by
    apply cast_injective
    rw [Matrix.map_mul,h.cast_change hs hi hj,h.cast_change hs hj hk,h.cast_change hs hi hk,
      ← RationalChange.mul_l,PunctureMark.cocycle _ _ _ hs hi hj hk]
  locallyConstant i j x hi hj := by
    let P := h.mark hs i
    let L := h.mark hs j
    apply (((P.near hi).and (L.near hj)).and (P.locallyConstant L hs hi hj)).mono
    intro y hy
    apply cast_injective
    rw [h.cast_change hs hy.1.1 hy.1.2,h.cast_change hs hi hj,hy.2]
  polarized i _ hi := ((h.mark hs i).hodge hs hi).1
  isometry i j x hi hj v u := by
    dsimp only
    rw [h.cast_change hs hi hj]
    exact ((h.mark hs i).integral_isometry (h.mark hs j) hs hi hj).2 v u
  compatibility i j x hi hj p := by
    rw [h.cast_change hs hi hj]
    exact (h.mark hs i).compatibility (h.mark hs j) hs hi hj p
  transversality i d f hf hi := ((h.mark hs i).hodge hs hi.self_of_nhds).2 d f hf rfl

theorem restrict_extension : (h.extension hs).restrictOpen ho = V := by
  refine eq_of_fields _ _ rfl rfl ?_ ?_ ?_ ?_
  · funext i
    ext y
    change y.val ∈ (h.mark hs i.val).W ↔ _
    rw [h.mark_val hs i,V.mem_oldMark]
  · exact funext fun i => funext fun j => funext fun x => h.change_val hs i j x
  · funext i
    change (h.mark hs i.val).Q = _
    rw [h.mark_val hs i]
    rfl
  funext i y
  change (h.mark hs i.val).splitting hs y.val = _
  rw [PunctureMark.splitting_val,h.mark_val hs i]
  rfl

include h hs in
theorem hasCompactExtension (hc : M.ClassicallyCompact) : V.HasCompactExtension := by
  rw [← h.restrict_extension hs]
  exact (h.extension hs).hasCompactExtension_restrictOpen hs hc ho

end TrivialLocalMonodromy

theorem trivialLocalMonodromy_iff (V : Variation (M.restrictOpen ho) r) (hs : M.Smooth) :
    V.TrivialLocalMonodromy ↔ ∃ W : Variation M r, W.restrictOpen ho = V :=
  ⟨fun h => ⟨h.extension hs,h.restrict_extension hs⟩,fun ⟨W,hW⟩ => hW ▸ W.trivialLocalMonodromy_restrictOpen ho⟩

end ZilberPink.Coordinates.Variation
