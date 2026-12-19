import ZilberPink.AMUnique
import ZilberPink.NFMonodromy

/-!
# Extending the moving system over the rationals or a p-adic field

The coefficient comparison and trace invariance are explicit
hypotheses. The conclusion includes uniqueness among *all*
bracket-preserving extensions, even discontinuous ones.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Arithmetic Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) {Γ : Type*} [Group Γ] {N : Subgroup Γ} [N.Normal]
    (R : D.moving.variation.monodromyGroup z → Square ℤ D.s)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l)

include hR

theorem rational_extension (σ : N →* Square ℚ D.s)
    (he : range σ = range (fun j => (R j).map (Int.castRingHom ℚ)))
    (hi : ∀ g a, (σ (conj N g a)).trace = (σ a).trace) :
    ∃ A : D.AdjointExtension σ, (∀ C : D.AdjointExtension σ, C = A) ∧
      ∃ L : Submodule ℤ (Fin D.s → ℚ), L.FG ∧ Submodule.span ℚ (L : Set (Fin D.s → ℚ)) = ⊤ ∧
        ∀ g x, x ∈ L → A.action g x ∈ L := by
  obtain ⟨B⟩ := D.moving.variation.exists_monodromySplit_smooth hs z
  have H := B.movingData_field R hR σ he hi
  have h (a : N) (x : Fin D.s → ℚ) : D.E.adjointMap ℚ ((σ a).mulVec x) * σ a = σ a * D.E.adjointMap ℚ x := by
    obtain ⟨j, hj⟩ := he.subset (mem_range_self a)
    obtain ⟨γ, hγ⟩ := j.property
    rw [← hj]
    exact D.adjoint_loop ℚ (R j) γ ((hR j).trans (congrArg RationalChange.l hγ.symm)) x
  let A := D.extendAdjoint B H h
  refine ⟨A, fun C => C.unique A B H, ?_⟩
  obtain ⟨P, hP, hp⟩ := exists_integer_lattice_bound σ R he.subset
  exact (D.adjointFrame B H).invariant_lattice ℤ P hP hp

theorem padic_extension [TopologicalSpace Γ] [IsTopologicalGroup Γ] {p : ℕ} [Fact p.Prime]
    (σ : N →* Square ℚ_[p] D.s) (hc : Continuous σ)
    (hl : range (fun j => (R j).map (Int.castRingHom ℚ_[p])) ⊆ range σ)
    (hu : range σ ⊆ closure (range fun j => (R j).map (Int.castRingHom ℚ_[p])))
    (hi : ∀ g a, (σ (conj N g a)).trace = (σ a).trace) :
    ∃ A : D.AdjointExtension σ, (∀ C : D.AdjointExtension σ, C = A) ∧
      (∀ x, Continuous (fun g => A.action g x)) ∧
      ∃ L : Submodule ℤ_[p] (Fin D.s → ℚ_[p]), L.FG ∧ Submodule.span ℚ_[p] (L : Set (Fin D.s → ℚ_[p])) = ⊤ ∧
        ∀ g x, x ∈ L → A.action g x ∈ L := by
  obtain ⟨B⟩ := D.moving.variation.exists_monodromySplit_smooth hs z
  have H := B.movingData_dense R hR σ hl hu hi
  let F := D.adjointFrame B H
  let A := D.extendAdjoint B H (fun a x => D.adjoint_closure R hR (hu (mem_range_self a)) x)
  refine ⟨A, fun C => C.unique A B H, ?_, ?_⟩
  · intro x
    apply F.continuous_extension (hc.subtype_mk _)
    exact (D.adjointEquiv B ℚ_[p]).symm.toLinearMap.continuous_of_finiteDimensional.comp
      ((B.E.asVector ℚ_[p]).continuous_of_finiteDimensional.comp continuous_subtype_val)
  obtain ⟨P, hP, hp⟩ := exists_padic_lattice_bound σ R hu
  exact F.invariant_lattice ℤ_[p] P hP hp

end ZilberPink.Coordinates.Variation.MonodromySplit
