import ZilberPink.ARTorusHull
import ZilberPink.TSSplittings

/-!
# The rational representation on a Hodge subquotient

Preservation of a subspace and of a quotient kernel propagates
from the generating operators to their rational hull. The
construction also applies to a joint torus on slots of
different weights.
-/

namespace ZilberPink.Coordinates

/-- A rational subspace of a space of dimension `t`, together
with a rational surjection onto a space of dimension `s`. -/
structure RationalSubquotient (t s : ℕ) where
  m : ℕ
  inclusion : Matrix (Fin t) (Fin m) ℂ
  projection : Matrix (Fin s) (Fin m) ℂ
  inj : Function.Injective inclusion.mulVec
  surj : Function.Surjective projection.mulVec
  rational_inclusion : ∀ σ : ℂ ≃+* ℂ, inclusion.map σ = inclusion
  rational_projection : ∀ σ : ℂ ≃+* ℂ, projection.map σ = projection

namespace RationalSubquotient

variable {r t s : ℕ} (P : RationalSubquotient t s)

/-- The operator on the subspace is existential. -/
def Intertwines (T : Mat t) (S : Mat s) : Prop :=
  ∃ B : Mat P.m, T * P.inclusion = P.inclusion * B ∧ P.projection * B = S * P.projection

noncomputable def restriction : MTQuotient t P.m :=
  (MTQuotient.exists_of_injective P.inclusion P.rational_inclusion P.inj).choose

theorem restriction_section : P.restriction.sectionMap = P.inclusion :=
  (MTQuotient.exists_of_injective P.inclusion P.rational_inclusion P.inj).choose_spec

noncomputable def quotient : MTQuotient P.m s :=
  (MTQuotient.exists_of_surjective P.projection P.rational_projection P.surj).choose

theorem quotient_q : P.quotient.q = P.projection :=
  (MTQuotient.exists_of_surjective P.projection P.rational_projection P.surj).choose_spec

noncomputable def induced (T : Mat t) : Mat s := P.quotient.l (P.restriction.l T)

theorem intertwines_iff (T : Mat t) (S : Mat s) :
    P.Intertwines T S ↔ P.restriction.Preserves T ∧
      P.quotient.Respects (P.restriction.l T) ∧ P.induced T = S := by
  unfold Intertwines
  rw [← P.restriction_section, ← P.quotient_q]
  constructor
  · rintro ⟨B, hB, hS⟩
    obtain ⟨hi, he⟩ := P.restriction.preserves_of_intertwines hB
    have hq := P.quotient.l_eq hS
    exact ⟨hi, by rw [MTQuotient.Respects, he, hq, hS], by rw [induced, he, hq]⟩
  · rintro ⟨hi, hq, rfl⟩
    exact ⟨_, hi, hq⟩

theorem induced_eq {T : Mat t} {S : Mat s} (h : P.Intertwines T S) : P.induced T = S :=
  ((P.intertwines_iff T S).mp h).2.2

variable {U : ℂ → Mat r} {F : Mat r → Mat t} {W : ℂ → Mat s}

/-- The induced action is multiplicative on the entire
rational hull, even if the chosen auxiliary inverses are
not equivariant. -/
theorem regularHom (hd : ∀ z ≠ 0, (U z).det ≠ 0)
    (h : RegularHom (torusHull U) F)
    (hi : ∀ z ≠ 0, P.Intertwines (F (U z)) (W z)) :
    RegularHom (torusHull U) (P.induced ∘ F) ∧
      ∀ A ∈ torusHull U, P.Intertwines (F A) (P.induced (F A)) := by
  have hG := rational_torusHull hd
  have hp : ∀ A ∈ torusHull U, P.restriction.Preserves (F A) := by
    intro A hA
    refine (hA _ (h.rational_preimage hG P.restriction.rational_preserves) ?_).2.2
    intro z hz
    have hu := mem_torusHull U hz
    exact ⟨hu, h.det_ne hG hu, ((P.intertwines_iff _ _).mp (hi z hz)).1⟩
  have hk := P.restriction.regularHom_restriction h hp
  have hq : ∀ A ∈ torusHull U, P.quotient.Respects (P.restriction.l (F A)) := by
    intro A hA
    refine (hA _ (hk.rational_preimage hG P.quotient.rational_respects) ?_).2.2
    intro z hz
    have hu := mem_torusHull U hz
    exact ⟨hu, hk.det_ne hG hu, ((P.intertwines_iff _ _).mp (hi z hz)).2.1⟩
  exact ⟨P.quotient.regularHom_quotient hk hq,
    fun A hA => (P.intertwines_iff _ _).mpr ⟨hp A hA, hq A hA, rfl⟩⟩

end RationalSubquotient
end ZilberPink.Coordinates
