import ZilberPink.BBTSquareDomain
import ZilberPink.BBTSquareClasses
import ZilberPink.RationalEmbedding

/-!
# Modular invariants on the product domain
-/

namespace ZilberPink.Legendre.ModularSquare

open Coordinates DomainQuotient Set HodgeSum Function Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

structure FullDomain (D : Set Flags) : Prop where
  displays : ∀ C : D, ∃ u, Displays C.val.val u
  contains : ∀ u, flag u ∈ D
  saturated : LocallySaturated level D
  charts : ∀ x : DomainQuotient level D, ∃ k, Nonempty (EmbeddingChart x k)

theorem fullDomain {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} (A B : Legendre.Parameter M) (hs : M.Smooth)
    (ha : (system A B).data.a (whole X) = 2) (z : X) : FullDomain ((system A B).hodgeDomain z) := by
  let V := system A B
  have hl := arithmetic_level A B hs z ha
  refine ⟨displays_domain A B hs z,flag_mem_domain A B hs z ha,?_,?_⟩
  · exact V.hodgeDomain_locallySaturated isometry (V.normalizes_of_preserves_domain hs z hl.1) hs
  exact V.exists_domainEmbeddingChart hs (monodromy_le_level A B z) hl.domain

variable {D : Set Flags} (hD : FullDomain D)

def invariant (t : DomainQuotient level D) : Vec 2 :=
  frameJ (surjective_project t).choose.val.val

include hD in
private theorem invariant_props : Continuous (invariant (D := D)) ∧
    (∀ y : DomainQuotient level D, Holomorphic univ y invariant) ∧
    ∀ C : D, invariant (DomainQuotient.project C) = frameJ C.val.val := by
  have hp := (isOpenQuotientMap isometry hD.saturated).isQuotientMap
  have hs (i : Fin 2) : ∃ g : DomainQuotient level D → ℂ, Continuous g ∧
      (∀ y, Holomorphic univ y g) ∧ ∀ C : D, g (DomainQuotient.project C) = frameJ C.val.val i := by
    fin_cases i
    · apply Modular.exists_projection_coordinate (projLeft 2 2) hp project_fst
      intro C
      obtain ⟨u,hu⟩ := hD.displays C
      exact ⟨_,hu.fst⟩
    · apply Modular.exists_projection_coordinate (projRight 2 2) hp project_snd
      intro C
      obtain ⟨u,hu⟩ := hD.displays C
      exact ⟨_,hu.snd⟩
  choose g hg hg' he using hs
  have hi : invariant (D := D) = fun y i => g i y := by
    funext y i
    exact ((he i _).symm.trans (congrArg (g i) (surjective_project y).choose_spec))
  rw [hi]
  refine ⟨continuous_pi hg,?_,fun C => funext fun i => he i C⟩
  intro y
  obtain ⟨C,rfl⟩ := surjective_project y
  choose F hF hFe using fun i => (holomorphic_at_project isometry hD.saturated univ C _).mp (hg' i _)
  exact ⟨C,rfl,fun T i => F i T,AnalyticAt.pi hF,(eventually_all.mpr hFe).mono fun _ h ht =>
    funext fun i => h i ht⟩

include hD
theorem continuous_invariant : Continuous (invariant (D := D)) := (invariant_props hD).1

theorem holomorphic_invariant (t : DomainQuotient level D) : Holomorphic univ t invariant :=
  (invariant_props hD).2.1 t

theorem invariant_project (C : D) : invariant (DomainQuotient.project C) = frameJ C.val.val :=
  (invariant_props hD).2.2 C

theorem injective_invariant : Injective (invariant (D := D)) := by
  intro t u he
  obtain ⟨C,rfl⟩ := surjective_project t
  obtain ⟨B,rfl⟩ := surjective_project u
  obtain ⟨v,hv⟩ := hD.displays C
  obtain ⟨w,hw⟩ := hD.displays B
  rw [invariant_project hD,invariant_project hD] at he
  exact Subtype.ext (mk_eq_of_frameJ _ _ hv hw he)

end
end ZilberPink.Legendre.ModularSquare
