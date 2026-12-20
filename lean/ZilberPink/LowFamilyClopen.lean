import ZilberPink.LowFamilyAtlas
import ZilberPink.LowFamilyMoves

/-!
# The interior of a closed marked locus is open and closed
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Fuchsian.Infinitesimal.Equations.ProjectionPatches
open Fuchsian.Infinitesimal.Equations.Filtered.Exceptional

namespace Configuration

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {P : X → Finset ℂ}
    {x : X} {y : Y} {k n q : ℕ}

open PathCover Fuchsian.Infinitesimal.Equations.Filtered

/-- No uniform bound on the rank and no uniform choice of
loops or of a variation is imposed. -/
def LocallyMarked (P : X → Finset ℂ) (A : Set X) : Prop :=
  ∀ x ∈ A, ∃ (r : ℕ) (V : Variation (AffineLine.model (P x)) r)
    (b : punctured (P x)) (S : Set (Path b b)), IsAlgebraic ℚ b.val ∧ S.Finite ∧
      ∀ᶠ y in 𝓝 x, y ∈ A ↔ Carries V b S (P y)

variable {A : Set X} (H : LocallyMarked P A) (E : Patch P x k n q)

include H in
theorem Patch.persists {t : Vec k} (ht : t ∈ E.D.U) (ha : E.f t ∈ A) (hn : E.D.g t ∉ lowTuples n k) :
    ∀ᶠ u in 𝓝 t, E.f u ∈ A := by
  obtain ⟨r,V,b,S,hb,hs,he⟩ := H _ ha
  have h := he.self_of_nhds.mp ha
  have h' : Carries V b S (deleted E.s (E.D.g t)) := by rw [E.deleted_eq t ht];exact h
  filter_upwards [(E.continuous t ht).eventually he,carries_on_ball E.D hb hs ht h' hn,
    E.D.openU.mem_nhds ht] with u hu hv hu'
  exact hu.mpr (by rwa [E.deleted_eq u hu'] at hv)

include H in
theorem Patch.interior_of_nonexceptional (ha : x ∈ A) (hn : E.D.g E.b ∉ lowTuples n k) :
    x ∈ interior A :=
  mem_interior_iff_mem_nhds.mpr (E.open_test (E.persists H E.member (E.atCenter.symm ▸ ha) hn))

theorem LocallyMarked.clopen_interior (H : LocallyMarked P A) (hp : Atlas P) (hc : IsClosed A) :
    IsClopen (interior A) := by
  refine ⟨isClosed_of_closure_subset ?_,isOpen_interior⟩
  intro x hx
  obtain ⟨k,n,q,⟨E⟩⟩ := hp x
  let B := E.f ⁻¹' A
  have hd : E.D.U ∩ closure B ⊆ B := by
    rintro t ⟨ht,hh⟩
    by_contra h
    have hv := (E.continuous t ht).eventually (hc.isOpen_compl.mem_nhds h)
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hh _ hv
    exact hz hz'
  have hi : (E.D.U ∩ interior B).Nonempty := by
    obtain ⟨_,⟨u,hu,rfl⟩,ha⟩ := mem_closure_iff_nhds.mp hx _ (E.near _ (E.D.openU.mem_nhds E.member))
    exact ⟨u,hu,mem_interior_iff_mem_nhds.mpr ((E.continuous _ hu).eventually (mem_interior_iff_mem_nhds.mp ha))⟩
  have ho := (E.D.small (small_lowTuples k)).fills E.D.openU E.D.convex hd
    (fun t ht hv hn => E.persists H ht hv (fun h => hn ⟨ht,h⟩)) hi
  exact mem_interior_iff_mem_nhds.mpr (E.open_test (mem_of_superset (E.D.openU.mem_nhds E.member) ho))

end Configuration
end
end ZilberPink.Coordinates
