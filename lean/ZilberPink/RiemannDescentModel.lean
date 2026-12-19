import ZilberPink.RiemannDescentCoordinates

/-!
# A coordinate presentation with the full pointed field of moduli
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Model

variable {P : Finset ℂ} {z : punctured P} {n : ℕ} {M : Model P n}

def PointedFixed (u : M.layer z) (σ : baseAut z) : Prop :=
  ∃ e : M.Conjugate σ.val M, e.map u.val = u.val

theorem PointedFixed.mem {u : M.layer z} {σ : baseAut z} (h : PointedFixed u σ) : σ ∈ loopStabilizer u := by
  obtain ⟨e,he⟩ := h
  have hu : e.lift σ.property.1 u = u := Subtype.ext he
  intro a
  have hh := matches_profiniteAction z σ a n M M e u
  rw [hu] at hh
  rw [← hh]
  exact ⟨fun hv => e.lift_injective _ (hv.trans hu.symm),fun hv => by rw [hv,hu]⟩

theorem Label.pointed [PathConnectedSpace M.Ω] {u : M.layer z} {hM : M.HasConjugates} (L : Label u hM)
    (σ : baseAut z) (hσ : σ ∈ loopStabilizer u) :
    PointedFixed (M := of L.coordinates) u σ := by
  let g : loopStabilizer u := ⟨σ,hσ⟩
  have e : (of L.coordinates).Conjugate σ.val (of L.coordinates) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨_,L.pos_back g x⟩
    rintro _ ⟨x,rfl⟩
    exact ⟨_,mem_range_self (back u hM g x),L.pos_invariant g x⟩
  refine ⟨e,(of L.coordinates).F.pos_inj ?_⟩
  have h := L.pos_invariant g u.val
  rw [back_mark] at h
  exact (e.pos u.val).trans h

theorem exists_pointed [PathConnectedSpace M.Ω] (h : M.IsArithmetic) (hM : M.HasConjugates)
    (u : M.layer z) (hz : IsAlgebraic ℚ z.val) :
    ∃ d, ∃ F : M.S.CoordinatesOn d, ∀ σ : baseAut z,
      PointedFixed (M := of F) u σ ↔ σ ∈ loopStabilizer u := by
  obtain ⟨L⟩ := exists_label u hM h hz
  exact ⟨_,L.coordinates,fun σ => ⟨fun ho => ho.mem, L.pointed σ⟩⟩

end Model

end
end ZilberPink.RiemannCover
