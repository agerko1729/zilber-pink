import ZilberPink.AMCriterion
import ZilberPink.AZSubgroup

/-!
# Orbit criterion with image in the geometric closure

Conjugation by the overgroup acts on the character of
the geometric subgroup. Its orbit is finite exactly when
a bracket-preserving extension with a full invariant lattice
and image in the polynomial closure of the geometric
matrices exists after shrinking the overgroup.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Arithmetic Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) {Γ : Type*} [Group Γ] {N : Subgroup Γ} [N.Normal]
    (R : D.moving.variation.monodromyGroup z → Square ℤ D.s)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l)

include hR

theorem rational_orbit_iff_geometric (σ : N →* Square ℚ D.s)
    (he : range σ = range (fun j => (R j).map (Int.castRingHom ℚ))) :
    (traceOrbit (conj N) (matrixTrace σ)).Finite ↔
      ∃ H : Subgroup Γ, N ≤ H ∧ H.FiniteIndex ∧
        ∃ A : D.AdjointExtension (insideRep σ H), (∀ C : D.AdjointExtension (insideRep σ H), C = A) ∧
          (∀ g, InClosure ℚ (range σ) (A.matrixAction g)) ∧
          ∃ L : Submodule ℤ (Fin D.s → ℚ), L.FG ∧ Submodule.span ℚ (L : Set (Fin D.s → ℚ)) = ⊤ ∧
            ∀ g x, x ∈ L → A.action g x ∈ L := by
  constructor
  · intro hf
    obtain ⟨H,hn,hfi,A,_⟩ := (D.rational_orbit_iff R hR σ he).mp hf
    let J := A.geometricSubgroup
    have hj : N ≤ J := A.le_geometricSubgroup hn
    have hi : J ≤ traceStabilizer (matrixTrace σ) :=
      insideRep_stable σ J hj A.restrictGeometric.action A.restrictGeometric.restricts
    obtain ⟨U,hu,ht⟩ := D.rational_extension R hR (insideRep σ J) ((insideRep_range σ J hj).trans he)
      (insideRep_invariant σ J hi)
    refine ⟨J,hj,A.finiteIndex_geometricSubgroup R hR he.symm.subset hn hfi,U,hu,?_,ht⟩
    rw [← hu A.restrictGeometric]
    exact A.restrictGeometric_inClosure hn
  rintro ⟨H,hn,hfi,A,_⟩
  exact traceOrbit_finite_of_le hfi (insideRep_stable σ H hn A.action A.restricts)

theorem padic_orbit_iff_geometric [TopologicalSpace Γ] [IsTopologicalGroup Γ] {p : ℕ} [Fact p.Prime]
    (σ : N →* Square ℚ_[p] D.s) (hc : Continuous σ)
    (hl : range (fun j => (R j).map (Int.castRingHom ℚ_[p])) ⊆ range σ)
    (hu : range σ ⊆ closure (range fun j => (R j).map (Int.castRingHom ℚ_[p]))) :
    (traceOrbit (conj N) (matrixTrace σ)).Finite ↔
      ∃ H : Subgroup Γ, N ≤ H ∧ H.FiniteIndex ∧ IsOpen (H : Set Γ) ∧
        ∃ A : D.AdjointExtension (insideRep σ H), (∀ C : D.AdjointExtension (insideRep σ H), C = A) ∧
          (∀ x, Continuous (fun g => A.action g x)) ∧
          (∀ g, InClosure ℚ_[p] (range σ) (A.matrixAction g)) ∧
          ∃ L : Submodule ℤ_[p] (Fin D.s → ℚ_[p]), L.FG ∧ Submodule.span ℚ_[p] (L : Set (Fin D.s → ℚ_[p])) = ⊤ ∧
            ∀ g x, x ∈ L → A.action g x ∈ L := by
  constructor
  · intro hf
    obtain ⟨H,hn,hfi,ho,A,_,hc',_⟩ := (D.padic_orbit_iff R hR σ hc hl hu).mp hf
    let J := A.geometricSubgroup
    have hj : N ≤ J := A.le_geometricSubgroup hn
    have hi : J ≤ traceStabilizer (matrixTrace σ) :=
      insideRep_stable σ J hj A.restrictGeometric.action A.restrictGeometric.restricts
    have he := insideRep_range σ J hj
    obtain ⟨U,hU,hcU,ht⟩ := D.padic_extension R hR (insideRep σ J) (insideRep_continuous σ J hc)
      (hl.trans he.symm.subset) (he.subset.trans hu) (insideRep_invariant σ J hi)
    refine ⟨J,hj,A.finiteIndex_geometricSubgroup R hR hl hn hfi,A.isOpen_geometricSubgroup R hR hl hn ho hc',
      U,hU,hcU,?_,ht⟩
    rw [← hU A.restrictGeometric]
    exact A.restrictGeometric_inClosure hn
  rintro ⟨H,hn,hfi,_,A,_⟩
  exact traceOrbit_finite_of_le hfi (insideRep_stable σ H hn A.action A.restricts)

end ZilberPink.Coordinates.Variation.MonodromySplit
