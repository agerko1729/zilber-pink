import ZilberPink.AMTheorem
import ZilberPink.AMShrink

/-!
# Exact orbit criterion for the moving variation

Conjugation by the overgroup acts on the character of
the geometric subgroup. Its orbit is finite exactly when
a bracket-preserving extension with a full invariant lattice
exists after shrinking the overgroup.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Arithmetic Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) {Γ : Type*} [Group Γ] {N : Subgroup Γ} [N.Normal]
    (R : D.moving.variation.monodromyGroup z → Square ℤ D.s)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l)

include hR

theorem rational_orbit_iff (σ : N →* Square ℚ D.s)
    (he : range σ = range (fun j => (R j).map (Int.castRingHom ℚ))) :
    (traceOrbit (conj N) (matrixTrace σ)).Finite ↔
      ∃ H : Subgroup Γ, N ≤ H ∧ H.FiniteIndex ∧
        ∃ A : D.AdjointExtension (insideRep σ H), (∀ C : D.AdjointExtension (insideRep σ H), C = A) ∧
          ∃ L : Submodule ℤ (Fin D.s → ℚ), L.FG ∧ Submodule.span ℚ (L : Set (Fin D.s → ℚ)) = ⊤ ∧
            ∀ g x, x ∈ L → A.action g x ∈ L := by
  constructor
  · intro hf
    let H := traceStabilizer (matrixTrace σ)
    have hn : N ≤ H := le_traceStabilizer σ
    refine ⟨H, hn, finiteIndex_traceStabilizer hf, ?_⟩
    exact D.rational_extension R hR (insideRep σ H) ((insideRep_range σ H hn).trans he)
      (insideRep_invariant σ H le_rfl)
  rintro ⟨H, hn, hf, A, _⟩
  exact traceOrbit_finite_of_le hf (insideRep_stable σ H hn A.action A.restricts)

theorem padic_orbit_iff [TopologicalSpace Γ] [IsTopologicalGroup Γ] {p : ℕ} [Fact p.Prime]
    (σ : N →* Square ℚ_[p] D.s) (hc : Continuous σ)
    (hl : range (fun j => (R j).map (Int.castRingHom ℚ_[p])) ⊆ range σ)
    (hu : range σ ⊆ closure (range fun j => (R j).map (Int.castRingHom ℚ_[p]))) :
    (traceOrbit (conj N) (matrixTrace σ)).Finite ↔
      ∃ H : Subgroup Γ, N ≤ H ∧ H.FiniteIndex ∧ IsOpen (H : Set Γ) ∧
        ∃ A : D.AdjointExtension (insideRep σ H), (∀ C : D.AdjointExtension (insideRep σ H), C = A) ∧
          (∀ x, Continuous (fun g => A.action g x)) ∧
          ∃ L : Submodule ℤ_[p] (Fin D.s → ℚ_[p]), L.FG ∧ Submodule.span ℚ_[p] (L : Set (Fin D.s → ℚ_[p])) = ⊤ ∧
            ∀ g x, x ∈ L → A.action g x ∈ L := by
  constructor
  · intro hf
    let H := traceStabilizer (matrixTrace σ)
    have hn : N ≤ H := le_traceStabilizer σ
    have he := insideRep_range σ H hn
    refine ⟨H, hn, finiteIndex_traceStabilizer hf, isOpen_traceStabilizer hf hc.matrix_trace, ?_⟩
    exact D.padic_extension R hR (insideRep σ H) (insideRep_continuous σ H hc)
      (hl.trans he.symm.subset) (he.subset.trans hu) (insideRep_invariant σ H le_rfl)
  rintro ⟨H, hn, hf, _, A, _⟩
  exact traceOrbit_finite_of_le hf (insideRep_stable σ H hn A.action A.restricts)

end ZilberPink.Coordinates.Variation.MonodromySplit
