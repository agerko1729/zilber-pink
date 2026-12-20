import ZilberPink.CharacterSlideGroup
import ZilberPink.LowFamilyLift

/-! Finiteness for pure slides gives finite geometric character orbits in every puncture family. -/

namespace ZilberPink.CharacterSlide

open Set Function Matrix Coordinates Module
noncomputable section

open Fuchsian PlaneVariation Infinitesimal AffineLine PathCover LogDegree
open Filter ScottMotion Energy.Characters MeridianOrbit
open scoped Topology Matrix.Norms.Frobenius

variable {l r : ℕ}

open Arithmetic Trace ClosedFamily

variable {P : Finset ℂ} (V : Variation (model P) r) (x : punctured P)

def unordered : Set (FundamentalGroup (punctured P) x → ℂ) :=
  {χ | ∃ e : Change ⟨P,x⟩ ⟨P,x⟩, Slide e ∧ ∀ g, χ g = (V.loopMatrices (classicalLine P) x (e.loops g)).trace}

theorem unordered_iff : (unordered V x).Finite ↔ (orbit V x).Finite := by
  constructor
  · intro h
    refine h.subset ?_
    rintro _ ⟨e,he,_,hh⟩
    exact ⟨e,he,hh⟩
  intro h
  let R (c : P → P) := {χ : FundamentalGroup (punctured P) x → ℂ |
    ∃ e : Change ⟨P,x⟩ ⟨P,x⟩, Slide e ∧ (∀ p : P, e.map p.val = (c p).val) ∧
      ∀ g, χ g = (V.loopMatrices (classicalLine P) x (e.loops g)).trace}
  have hr (c : P → P) : (R c).Finite := by
    rcases eq_empty_or_nonempty (R c) with hc | ⟨_,e,he,ht,_⟩
    · rw [hc]; exact finite_empty
    refine (h.image (fun χ => χ ∘ e.loops)).subset ?_
    rintro χ ⟨f,hf,hu,hg⟩
    refine ⟨χ ∘ e.loops.symm,⟨e.symm.trans f,he.symm.trans hf,?_,?_⟩,?_⟩
    · intro p hp
      have hv : e.map.symm p ∈ (P : Set ℂ) := (sites e.symm) ▸ mem_image_of_mem e.map.symm hp
      change f.map (e.map.symm p) = p
      exact (hu ⟨_,hv⟩).trans ((ht ⟨_,hv⟩).symm.trans (e.map.apply_symm_apply p))
    · intro g
      rw [Change.loops_trans,Change.loops_symm]
      exact hg _
    exact funext fun g => congrArg χ (e.loops.symm_apply_apply g)
  refine (finite_iUnion hr).subset ?_
  rintro χ ⟨e,he,hh⟩
  have hp (t : P) : e.map t.val ∈ (P : Set ℂ) := (sites e) ▸ mem_image_of_mem e.map t.property
  exact mem_iUnion.mpr ⟨fun t => ⟨e.map t.val,hp t⟩,e,he,fun _ => rfl,hh⟩

variable {B : Type} [TopologicalSpace B] (D : Family B l) (a : B) (W : Variation (model (D.X a).P) r)

theorem family_iff_cast :
    D.FiniteHodgeOrbit a W ↔
      (traceOrbit (D.action a) (fun g => (W.loopMatrices (classicalLine _) (D.X a).w g).trace)).Finite := by
  have he : (fun g => (W.loopMatrices (classicalLine _) (D.X a).w g).trace) = (Int.castRingHom ℂ) ∘ D.hodgeTrace a W := by
    funext g
    simp only [Function.comp_apply,D.hodgeTrace_fiber]
    exact (character_cast W (D.X a).w g).symm
  rw [he]
  exact (ScalarOrbit.map_orbit (D.action a) (Int.castRingHom ℂ) Int.cast_injective (D.hodgeTrace a W)).1.symm

theorem finite_in_family (h : Cyclic W (D.X a).w) : D.FiniteHodgeOrbit a W := by
  rw [family_iff_cast]
  apply ((unordered_iff W (D.X a).w).mpr ((finite_iff_cyclic W (D.X a).w).mpr h)).subset
  rintro _ ⟨g,rfl⟩
  obtain ⟨e,he,ht⟩ := realizes_action D a g
  exact ⟨e,he,fun t => by dsimp only [Function.comp_apply]; rw [ht]⟩

theorem lift_in_family (h : Cyclic W (D.X a).w) (E : W.MonodromySplit (smooth _) (mark (D.X a).w)) :
    Nonempty (D.VerticalLift a W E) :=
  (D.finite_iff_verticalLift a W E).mp (finite_in_family D a W h)

end
end ZilberPink.CharacterSlide
