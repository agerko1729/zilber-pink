import ZilberPink.AVSRealization
import ZilberPink.AVSDense

/-!
# Realization of the rational and p-adic square

An exact or dense comparison on the moving part
transfers to the square. The coefficient-ring span
of the geometric orbit of the seed is a full lattice.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set Arithmetic EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) (B : D.moving.variation.SquareSpan z hs)
    {K Γ : Type*} [Field K] [CharZero K] [Group Γ] {N : Subgroup Γ} [N.Normal]
    {σ : N →* Square K D.s} (A : D.AdjointExtension σ)

namespace BettiSquareExtension

variable {D B A}

def HasSeedLattice (E : D.BettiSquareExtension B A) (C : Type*) [CommRing C] [Algebra C K] : Prop :=
  (B.seedLattice σ C).FG ∧ Submodule.span K (B.seedLattice σ C : Set (Fin B.s → K)) = ⊤ ∧
    (fun i => (B.encodeInt 1 i : K)) ∈ B.seedLattice σ C ∧
    ∀ g x, x ∈ B.seedLattice σ C → (E.matrix g).mulVec x ∈ B.seedLattice σ C

end BettiSquareExtension

variable (R : D.moving.variation.monodromyGroup z → Square ℤ D.s)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l)
    (S : B.sub.variation.monodromyGroup ⟨z,z⟩ → Square ℤ B.s)
    (hS : ∀ j, (S j).map (Int.castRingHom ℂ) = j.val.l)

theorem hasSeedLattice_extendBettiSquare
    (hl : range (fun j => (R j).map (Int.castRingHom K)) ⊆ range σ)
    (he : Submodule.span K (range σ) = Submodule.span K (range fun j => (R j).map (Int.castRingHom K)))
    (hz : ∀ g, InClosure K (range σ) (A.matrixAction g))
    (C : Type*) [CommRing C] [Algebra C K] [IsNoetherianRing C]
    (P : Submodule C (matrixSpan σ)) (hP : P.FG) (hp : ∀ a, matrixSpanRep σ a ∈ P) :
    (D.extendBettiSquare B A R hR hl he hz).HasSeedLattice C :=
  ⟨B.fg_seedLattice R hR σ he C P hP hp, B.span_seedLattice R hR σ he C, B.seed_mem_lattice σ C,
    B.stable_seedLattice R hR σ he A.matrixAction hz C A.matrixAction_restricts⟩

include hR hS

theorem rational_geometric_square {σ : N →* Square ℚ D.s} (A : D.AdjointExtension σ)
    (hh : range σ = range (fun j => (R j).map (Int.castRingHom ℚ)))
    (hz : ∀ g, InClosure ℚ (range σ) (A.matrixAction g)) :
    ∃ E : D.BettiSquareExtension B A, E.HasSeedLattice ℤ ∧
      range E.geometric = range (fun j => (S j).map (Int.castRingHom ℚ)) := by
  have he := congrArg (Submodule.span ℚ) hh
  obtain ⟨P,hP,hp⟩ := exists_integer_lattice_bound σ R hh.subset
  refine ⟨D.extendBettiSquare B A R hR hh.symm.subset he hz,
    D.hasSeedLattice_extendBettiSquare B A R hR hh.symm.subset he hz ℤ P hP hp, ?_⟩
  exact B.geometricAction_eq_loops R hR σ he A.matrixAction hz A.matrixAction_restricts S hS hh

theorem padic_geometric_square [TopologicalSpace Γ] [IsTopologicalGroup Γ] {p : ℕ} [Fact p.Prime]
    {σ : N →* Square ℚ_[p] D.s} (A : D.AdjointExtension σ) (hc : ∀ x, Continuous (fun g => A.action g x))
    (hl : range (fun j => (R j).map (Int.castRingHom ℚ_[p])) ⊆ range σ)
    (hu : range σ ⊆ closure (range fun j => (R j).map (Int.castRingHom ℚ_[p])))
    (hz : ∀ g, InClosure ℚ_[p] (range σ) (A.matrixAction g)) :
    ∃ E : D.BettiSquareExtension B A, Continuous E.matrix ∧ E.HasSeedLattice ℤ_[p] ∧
      range (fun j => (S j).map (Int.castRingHom ℚ_[p])) ⊆ range E.geometric ∧
      range E.geometric ⊆ closure (range fun j => (S j).map (Int.castRingHom ℚ_[p])) := by
  let U := Submodule.span ℚ_[p] (range fun j => (R j).map (Int.castRingHom ℚ_[p]))
  have he : Submodule.span ℚ_[p] (range σ) = U := le_antisymm
    (Submodule.span_le.mpr (hu.trans (closure_minimal Submodule.subset_span U.closed_of_finiteDimensional)))
    (Submodule.span_mono hl)
  obtain ⟨P,hP,hp⟩ := exists_padic_lattice_bound σ R hu
  refine ⟨D.extendBettiSquare B A R hR hl he hz,
    B.continuous_fiberAction R hR σ he A.matrixAction hz (A.continuous_matrixAction hc),
    D.hasSeedLattice_extendBettiSquare B A R hR hl he hz ℤ_[p] P hP hp, ?_, ?_⟩
  · exact B.loops_subset_geometricAction R hR σ he A.matrixAction hz A.matrixAction_restricts S hS hl
  exact B.geometricAction_subset_closure R hR σ he A.matrixAction hz A.matrixAction_restricts S hS hu

end ZilberPink.Coordinates.Variation.MonodromySplit
