import ZilberPink.ComponentAction
import ZilberPink.EquationsDescent
import ZilberPink.IncidenceRecovery

/-!
# The arithmetic closure in a fixed projective model

Intersect loci of homogeneous equations over the algebraic
numbers. On an invariant model the closure of an irreducible
subvariety is irreducible. Each component has finite orbit,
hence descends individually.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Chow

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)

include M in
theorem coordinates_pos (x : X) : 0 < n := by
  by_contra h
  apply M.nonzero x
  funext i
  have hi := i.isLt
  omega

/-- Intersection in the given base, including when it is quasi-projective. -/
def arithmeticClosure (A : Set X) : Set X :=
  ⋂₀ {Z | DefinedOverAlgebraics M.chow Z ∧ A ⊆ Z}

theorem subset_arithmeticClosure (A : Set X) : A ⊆ M.arithmeticClosure A :=
  subset_sInter fun _ h => h.2

theorem arithmeticClosure_minimal {A Z : Set X}
    (hz : DefinedOverAlgebraics M.chow Z) (h : A ⊆ Z) : M.arithmeticClosure A ⊆ Z :=
  sInter_subset_of_mem ⟨hz, h⟩

theorem arithmeticClosure_mono : Monotone M.arithmeticClosure :=
  fun _ _ h => subset_sInter fun _ hz => M.arithmeticClosure_minimal hz.1 (h.trans hz.2)

theorem arithmeticClosure_closed (A : Set X) : IsClosed (M.arithmeticClosure A) := by
  apply isClosed_sInter
  rintro Z ⟨hz, _⟩
  rcases Z.eq_empty_or_nonempty with rfl | ⟨x, _⟩
  · exact isClosed_empty
  · exact M.isClosed_of_described (described_of_definedOverAlgebraics (M.coordinates_pos x) hz)

namespace StableOverAlgebraics

variable {M} (h : M.StableOverAlgebraics)

theorem image_arithmeticClosure (A : Set X) (σ : ArithmeticAut) :
    h.act σ '' M.arithmeticClosure A = M.arithmeticClosure A := by
  have hi (τ : ArithmeticAut) : h.act τ '' M.arithmeticClosure A ⊆ M.arithmeticClosure A := by
    apply subset_sInter
    rintro Z ⟨hZ, ha⟩
    exact (image_mono (M.arithmeticClosure_minimal hZ ha)).trans
      (h.image_eq_of_definedOverAlgebraics hZ τ).subset
  refine Subset.antisymm (hi σ) ?_
  intro x hx
  have hm := hi σ.symm (mem_image_of_mem (h.act σ.symm) hx)
  rw [h.act_symm] at hm
  exact ⟨_, hm, (h.act σ).apply_symm_apply x⟩

include h in
theorem arithmeticClosure_defined (A : Set X) :
    DefinedOverAlgebraics M.chow (M.arithmeticClosure A) :=
  (h.definedOverAlgebraics_iff_invariant (M.arithmeticClosure_closed A)).mpr
    (h.image_arithmeticClosure A)

include h in
theorem component_defined {A : Set X} (hA : IsClosed A) (hdef : DefinedOverAlgebraics M.chow A)
    {Z : Subvariety X} (hz : Z ∈ maximalMembers (inside A)) :
    DefinedOverAlgebraics M.chow (Z : Set X) := by
  letI := M.noetherian
  exact h.definedOverAlgebraics_of_finite_orbit Z.isClosed
    (finite_component_orbit h.act hA (h.image_eq_of_definedOverAlgebraics hdef) hz)

include h in
theorem arithmeticClosure_irreducible (Z : Subvariety X) :
    IsIrreducible (M.arithmeticClosure (Z : Set X)) := by
  letI := M.noetherian
  have hc := M.arithmeticClosure_closed (Z : Set X)
  obtain ⟨Y, hm, hzy⟩ := exists_maximal_inside (Z := Z) hc (M.subset_arithmeticClosure _)
  have hd := h.component_defined hc (h.arithmeticClosure_defined _) hm
  have he : M.arithmeticClosure (Z : Set X) = (Y : Set X) :=
    Subset.antisymm (M.arithmeticClosure_minimal hd hzy) hm.1
  rw [he]
  exact Y.isIrreducible

/-- Smallest subvariety defined over the algebraic numbers containing Z. -/
def envelope (Z : Subvariety X) : Subvariety X :=
  ⟨M.arithmeticClosure (Z : Set X), h.arithmeticClosure_irreducible Z,
    M.arithmeticClosure_closed _⟩

theorem le_envelope (Z : Subvariety X) : Z ≤ h.envelope Z := M.subset_arithmeticClosure _

theorem envelope_defined (Z : Subvariety X) :
    DefinedOverAlgebraics M.chow (h.envelope Z : Set X) := h.arithmeticClosure_defined _

theorem envelope_le {Z Y : Subvariety X} (hy : DefinedOverAlgebraics M.chow (Y : Set X))
    (hle : Z ≤ Y) : h.envelope Z ≤ Y :=
  M.arithmeticClosure_minimal hy hle

theorem envelope_eq_iff (Z : Subvariety X) :
    h.envelope Z = Z ↔ DefinedOverAlgebraics M.chow (Z : Set X) :=
  ⟨fun he => he ▸ h.envelope_defined Z, fun hz => le_antisymm (h.envelope_le hz le_rfl)
    (h.le_envelope Z)⟩

end StableOverAlgebraics
end ZilberPink.Coordinates.ProjectiveModel
