import ZilberPink.AdherenceChart

/-!
# Comparing all character values at the same exit point
-/

namespace ZilberPink.ComplexGerms

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
  {K W : Set X} {P : X → Y}

/-- An approaching point carries a connected family that leaves the patch.
Local constancy is needed only inside the patch. -/
def ExitsWith (W K : Set X) (P : X → Y) (t : X) : Prop :=
  ∃ (C : Type) (_ : TopologicalSpace C) (_ : PreconnectedSpace C) (f : C → X),
    Continuous f ∧ t ∈ range f ∧ (∃ c, f c ∉ W) ∧
    (∀ c, f c ∈ W → f c ∈ K ∧ ∀ᶠ b in 𝓝 c, P (f b) = P (f c))

theorem ExitsWith.matches {t : X} (h : ExitsWith W K P t) (ht : t ∈ W) (hw : IsOpen W)
    (hk : IsCompact K) (hp : ContinuousOn P K) : P t ∈ P '' (K \ W) := by
  obtain ⟨C,tc,pc,f,hf,⟨a,rfl⟩,⟨b,hb⟩,hc⟩ := h
  letI := tc
  letI := pc
  by_contra hn
  let S := f ⁻¹' (K ∩ P ⁻¹' {P (f a)})
  have hS : IsClosed S := (hp.preimage_isClosed_of_isClosed hk.isClosed isClosed_singleton).preimage hf
  have hW : S ⊆ f ⁻¹' W := by
    intro u hu
    by_contra h'
    exact hn ⟨f u,⟨hu.1,h'⟩,hu.2⟩
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    filter_upwards [(hw.preimage hf).eventually_mem (hW hu),(hc u (hW hu)).2] with v hv he
    exact ⟨(hc v hv).1,he.trans hu.2⟩
  have hu := IsClopen.eq_univ ⟨hS,ho⟩ (show S.Nonempty from ⟨a,(hc a ht).1,rfl⟩)
  exact hb (hW (hu.symm ▸ mem_univ b))

/-- For a product of Hausdorff spaces, the same witness realizes every
coordinate. The approaching points may all have different values. -/
theorem match_on_boundary {x : X} (hx : x ∈ K ∩ W) (hw : IsOpen W)
    (hk : IsCompact K) (hp : ContinuousOn P K) (h : ∃ᶠ t in 𝓝 x, ExitsWith W K P t) :
    ∃ z ∈ K \ W, P z = P x := by
  have hc := ((hk.diff hw).image_of_continuousOn (hp.mono diff_subset)).isClosed
  have h' : ∃ᶠ t in 𝓝 x, t ∈ K ∩ P ⁻¹' (P '' (K \ W)) := by
    refine (h.and_eventually (hw.eventually_mem hx.2)).mono ?_
    rintro t ⟨he,ht⟩
    refine ⟨?_,he.matches ht hw hk hp⟩
    obtain ⟨_,_,_,_,_,⟨a,rfl⟩,_,ha⟩ := he
    exact (ha a ht).1
  exact ((hp.preimage_isClosed_of_isClosed hk.isClosed hc).closure_subset
    (mem_closure_iff_frequently.mpr h')).2
end
end ZilberPink.ComplexGerms
