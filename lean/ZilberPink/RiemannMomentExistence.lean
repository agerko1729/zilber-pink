import ZilberPink.RiemannMomentConjugacy
import ZilberPink.RiemannMomentPresentation
import ZilberPink.RiemannMomentPath

/-!
# Conjugating finite covers and specializing their equations to algebraic numbers
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
open Coordinates Moments
variable {Ω : Type} [TopologicalSpace Ω] {P : Finset ℂ} {π : Ω → punctured P} [T2Space Ω] (S : Sheets π)

theorem Sheets.exists_conjugates :
    ∃ (n : ℕ) (F : S.CoordinatesOn n), (Model.of F).HasConjugates := by
  obtain ⟨n,m,a,e,he⟩ := exists_presentation S
  exact ⟨n,coordinates a S e he,fun σ hσ => conjugate a S e he σ hσ⟩

theorem Sheets.exists_arithmetic_coordinates (h : ∀ z ∈ P, IsAlgebraic ℚ z) :
    ∃ (n : ℕ) (F : S.CoordinatesOn n), (Model.of F).IsArithmetic ∧ (Model.of F).HasConjugates := by
  obtain ⟨n,m,a,e,he⟩ := exists_presentation S
  obtain ⟨b,hb,f,hf⟩ := exists_arithmetic_move a h
  let g := e.trans f
  have hg (x) : (plane b).proj (g x) = π x := (hf _).trans (he x)
  let F := coordinates b S g hg
  refine ⟨n,F,?_,fun σ hσ => conjugate b S g hg σ hσ⟩
  intro σ x
  change σ ∘ F.pos x ∈ range F.pos
  have he' := transform_locus b σ.toRingEquiv (algebraic_preserves h σ)
  have hb' : transform b σ.toRingEquiv (algebraic_preserves h σ) = b :=
    Subtype.ext (funext fun i => σ.fix (hb i))
  have hr : range F.pos = Moments.locus b := range_pos b S g hg
  rw [hb',← hr] at he'
  rw [← he']
  exact mem_image_of_mem _ (mem_range_self _)

end
end ZilberPink.RiemannCover
