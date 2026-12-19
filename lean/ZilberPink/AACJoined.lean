import ZilberPink.YPUniversal

/-!
# Paths in a dense subset of a connected space

Suppose pairs of nearby points of the dense subset
can always be joined in it. The closure of each
path component is then open in the ambient space.
-/

namespace ZilberPink.PathCover

open Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {U : Set X}

theorem joined_dense [PreconnectedSpace X] (hd : Dense U)
    (h : ∀ x : X, ∃ V ∈ 𝓝 x, ∀ y ∈ V ∩ U, ∀ z ∈ V ∩ U, JoinedIn U y z)
    {p q : X} (hp : p ∈ U) (hq : q ∈ U) : JoinedIn U p q := by
  let G := {x | JoinedIn U p x}
  have hc (x : X) (hx : x ∈ closure G) : ∃ V ∈ 𝓝 x, V ∩ U ⊆ G := by
    obtain ⟨V, hv, ht⟩ := h x
    obtain ⟨y, hy, he⟩ := mem_closure_iff_nhds.mp hx _ hv
    exact ⟨V, hv, fun z hz => he.trans (ht y ⟨hy, he.target_mem⟩ z hz)⟩
  have ho : IsOpen (closure G) := isOpen_iff_mem_nhds.mpr fun x hx => by
    obtain ⟨V, hv, he⟩ := hc x hx
    filter_upwards [eventually_mem_nhds_iff.mpr hv] with y hy
    refine mem_closure_iff_nhds.mpr fun T hT => ?_
    obtain ⟨z, hz, hu⟩ := mem_closure_iff_nhds.mp (hd y) _ (inter_mem hT hy)
    exact ⟨z, hz.1, he ⟨hz.2,hu⟩⟩
  have hh : (closure G).Nonempty := ⟨p, subset_closure (JoinedIn.refl hp)⟩
  have hg : q ∈ closure G := by rw [IsClopen.eq_univ ⟨isClosed_closure,ho⟩ hh]; trivial
  obtain ⟨V,hV,hg'⟩ := hc q hg
  exact hg' ⟨mem_of_mem_nhds hV,hq⟩

def LocalPaths (U : Set X) : Prop :=
  ∀ x : X, ∀ W ∈ 𝓝 x, ∃ V ∈ 𝓝 x, ∀ y ∈ V ∩ U, ∀ z ∈ V ∩ U, JoinedIn (W ∩ U) y z

theorem LocalPaths.lift {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] {π : Y → X}
    (h : LocalPaths U) (hd : Dense U) (hπ : IsLocalHomeomorph π)
    {p q : Y} (hp : π p ∈ U) (hq : π q ∈ U) : JoinedIn (π ⁻¹' U) p q := by
  refine joined_dense (hd.preimage hπ.isOpenMap) ?_ hp hq
  intro x
  obtain ⟨e, he, rfl⟩ := hπ x
  obtain ⟨T,ht,hi⟩ := h (e x) e.target (e.open_target.mem_nhds (e.map_source he))
  refine ⟨e.source ∩ e ⁻¹' T, inter_mem (e.open_source.mem_nhds he) ((e.continuousAt he).eventually ht),
    fun y hy z hz => ?_⟩
  have hu := (hi (e y) ⟨hy.1.2,hy.2⟩ (e z) ⟨hz.1.2,hz.2⟩).map_continuousOn
    (e.symm.continuousOn.mono inter_subset_left)
  rw [e.left_inv hy.1.1, e.left_inv hz.1.1] at hu
  refine hu.mono ?_
  rintro _ ⟨t,ht',rfl⟩
  exact show e (e.symm t) ∈ U by rw [e.right_inv ht'.1]; exact ht'.2

end ZilberPink.PathCover
