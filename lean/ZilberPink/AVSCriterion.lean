import ZilberPink.AVSComparison
import ZilberPink.AZCriterion

/-!
# Finite character orbit and the Betti square

The geometric image on the moving representation is
supplied. The square variation and its representation
on the fiber product are constructed simultaneously.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set Arithmetic EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z)
    {Γ : Type*} [Group Γ] {N : Subgroup Γ} [N.Normal]
    (R : D.moving.variation.monodromyGroup z → Square ℤ D.s)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l)

include hR

theorem rational_orbit_iff_square (σ : N →* Square ℚ D.s)
    (he : range σ = range (fun j => (R j).map (Int.castRingHom ℚ))) :
    (traceOrbit (conj N) (matrixTrace σ)).Finite ↔
      ∃ (B : D.moving.variation.SquareSpan z hs)
        (S : B.sub.variation.monodromyGroup ⟨z,z⟩ →* Square ℤ B.s),
        (∀ j, (S j).map (Int.castRingHom ℂ) = j.val.l) ∧
        ∃ H : Subgroup Γ, N ≤ H ∧ H.FiniteIndex ∧
          ∃ A : D.AdjointExtension (insideRep σ H), (∀ C : D.AdjointExtension (insideRep σ H), C = A) ∧
            (∀ g, InClosure ℚ (range σ) (A.matrixAction g)) ∧
            ∃ E : D.BettiSquareExtension B A, E.HasSeedLattice ℤ ∧
              range E.geometric = range (fun j => (S j).map (Int.castRingHom ℚ)) := by
  constructor
  · intro hf
    obtain ⟨B⟩ := D.moving.variation.exists_squareSpan z hs D.fullLie
    obtain ⟨S,hS⟩ := B.sub.variation.exists_integral_monodromy_matrices ⟨z,z⟩
    obtain ⟨H,hn,hfi,A,hA,hz,_⟩ := (D.rational_orbit_iff_geometric R hR σ he).mp hf
    refine ⟨B,S,hS,H,hn,hfi,A,hA,hz,?_⟩
    have ht := insideRep_range σ H hn
    exact D.rational_geometric_square B R hR S hS A (ht.trans he) (fun g => ht.symm ▸ hz g)
  rintro ⟨_,_,_,H,hn,hfi,A,_⟩
  exact traceOrbit_finite_of_le hfi (insideRep_stable σ H hn A.action A.restricts)

theorem padic_orbit_iff_square [TopologicalSpace Γ] [IsTopologicalGroup Γ] {p : ℕ} [Fact p.Prime]
    (σ : N →* Square ℚ_[p] D.s) (hc : Continuous σ)
    (hl : range (fun j => (R j).map (Int.castRingHom ℚ_[p])) ⊆ range σ)
    (hu : range σ ⊆ closure (range fun j => (R j).map (Int.castRingHom ℚ_[p]))) :
    (traceOrbit (conj N) (matrixTrace σ)).Finite ↔
      ∃ (B : D.moving.variation.SquareSpan z hs)
        (S : B.sub.variation.monodromyGroup ⟨z,z⟩ →* Square ℤ B.s),
        (∀ j, (S j).map (Int.castRingHom ℂ) = j.val.l) ∧
        ∃ H : Subgroup Γ, N ≤ H ∧ H.FiniteIndex ∧ IsOpen (H : Set Γ) ∧
          ∃ A : D.AdjointExtension (insideRep σ H), (∀ C : D.AdjointExtension (insideRep σ H), C = A) ∧
            (∀ x, Continuous (fun g => A.action g x)) ∧
            (∀ g, InClosure ℚ_[p] (range σ) (A.matrixAction g)) ∧
            ∃ E : D.BettiSquareExtension B A, Continuous E.matrix ∧ E.HasSeedLattice ℤ_[p] ∧
              range (fun j => (S j).map (Int.castRingHom ℚ_[p])) ⊆ range E.geometric ∧
              range E.geometric ⊆ closure (range fun j => (S j).map (Int.castRingHom ℚ_[p])) := by
  constructor
  · intro hf
    obtain ⟨B⟩ := D.moving.variation.exists_squareSpan z hs D.fullLie
    obtain ⟨S,hS⟩ := B.sub.variation.exists_integral_monodromy_matrices ⟨z,z⟩
    obtain ⟨H,hn,hfi,ho,A,hA,hc',hz,_⟩ := (D.padic_orbit_iff_geometric R hR σ hc hl hu).mp hf
    refine ⟨B,S,hS,H,hn,hfi,ho,A,hA,hc',hz,?_⟩
    have ht := insideRep_range σ H hn
    exact D.padic_geometric_square B R hR S hS A hc' (hl.trans ht.symm.subset) (ht.subset.trans hu)
      (fun g => ht.symm ▸ hz g)
  rintro ⟨_,_,_,H,hn,hfi,_,A,_⟩
  exact traceOrbit_finite_of_le hfi (insideRep_stable σ H hn A.action A.restricts)

end ZilberPink.Coordinates.Variation.MonodromySplit
