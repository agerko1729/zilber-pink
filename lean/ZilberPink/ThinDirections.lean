import ZilberPink.AnalyticImageBoundary

/-!
# Thin images on complex lines

Testing at a countable dense set of nonzero parameters excludes
an open set of exceptional parameters on the line.
-/

namespace ZilberPink.Coordinates

open Set Filter TopologicalSpace
open scoped Topology

variable {k : ℕ} {T : Set (Vec k)}

namespace ThinImage

private theorem residual_countable (h : ThinImage T) (x v : Vec k → Vec k)
    (hm : ∀ t : ℂ, t ≠ 0 → IsMeagre {u | x u + t • v u ∈ T}) :
    ∀ᶠ u in residual (Vec k), {t : ℂ | x u + t • v u ∈ T}.Countable := by
  obtain ⟨D, hc, hd⟩ := exists_countable_dense ℂ
  let S := ⋃ t ∈ D \ {0}, {u | x u + t • v u ∈ T}
  have hS : IsMeagre S := isMeagre_biUnion (hc.mono diff_subset) fun t ht => hm t ht.2
  filter_upwards [hS] with u hu
  apply h.countable
  apply not_nonempty_iff_eq_empty.mp
  intro hn
  obtain ⟨t, ht, ht'⟩ := (hd.diff_singleton 0).exists_mem_open isOpen_interior hn
  have hm' := interior_subset ht'
  exact hu (mem_iUnion₂.mpr ⟨t, ht, hm'⟩)

theorem residual_directions (h : ThinImage T) (x : Vec k) :
    ∀ᶠ v in residual (Vec k), {t : ℂ | x + t • v ∈ T}.Countable := by
  apply h.residual_countable (fun _ => x) id
  intro t ht
  let e := (Homeomorph.smulOfNeZero t ht).trans (Homeomorph.addLeft x)
  exact h.meagre.preimage_of_isOpenMap e.continuous e.isOpenMap

theorem residual_translates (h : ThinImage T) (v : Vec k) :
    ∀ᶠ x in residual (Vec k), {t : ℂ | x + t • v ∈ T}.Countable := by
  apply h.residual_countable id (fun _ => v)
  intro t _
  let e := Homeomorph.addRight (t • v)
  exact h.meagre.preimage_of_isOpenMap e.continuous e.isOpenMap

theorem exists_direction (h : ThinImage T) (x : Vec k) {E : Set (Vec k)} (hE : IsMeagre E) :
    ∃ v ∉ E, {t : ℂ | x + t • v ∈ T}.Countable :=
  (dense_of_mem_residual (inter_mem hE (h.residual_directions x))).nonempty

end ThinImage
end ZilberPink.Coordinates
