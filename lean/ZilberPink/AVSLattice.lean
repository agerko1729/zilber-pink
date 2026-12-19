import ZilberPink.AVSExtension
import ZilberPink.APPadic

/-!
# A lattice for the fiber product

The coefficient-ring span of the encoded geometric
matrices contains the seed. Equal quotient images
ensure the two-sided action permutes these generators.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set Arithmetic EndHodge HodgeSum

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {z : X} {hs : M.Smooth}
    (B : V.SquareSpan z hs) {K Γ : Type*} [Field K] [CharZero K] [Group Γ]
    {N : Subgroup Γ} (R : V.monodromyGroup z → Square ℤ r)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l) (σ : N →* Square K r)
    (he : Submodule.span K (range σ) = Submodule.span K (range fun j => (R j).map (Int.castRingHom K)))
    (ρ : Γ →* Square K r) (hz : ∀ g, InClosure K (range σ) (ρ g)) [N.Normal]

theorem fiberAction_span (hr : ∀ a : N, ρ a = σ a) (g : fiberPair N) (a : N) :
    (B.fiberAction R hR σ he ρ hz g).mulVec (B.encodeField K (σ a)) =
      B.encodeField K (σ ⟨g.val.2 * a.val * g.val.1⁻¹, fiberPair_mem N g a⟩) := by
  change (B.squareAction R hR σ he ρ hz g.val).mulVec (B.matrixSpanEquiv R hR σ he (matrixSpanRep σ a)) = _
  rw [squareAction_intertwine, twoSided_geometric σ ρ hz hr]
  rfl

variable (C : Type*) [CommRing C] [Algebra C K] [IsNoetherianRing C]

noncomputable def seedLattice : Submodule C (Fin B.s → K) :=
  Submodule.span C (range fun a => B.encodeField K (σ a))

omit [CharZero K] [N.Normal] [IsNoetherianRing C] in
theorem seed_mem_lattice : (fun i => (B.encodeInt 1 i : K)) ∈ B.seedLattice σ C := by
  rw [← B.encodeField_one]
  exact Submodule.subset_span ⟨1,congrArg (B.encodeField K) (map_one σ)⟩

include hR he in
omit [N.Normal] in
theorem fg_seedLattice (P : Submodule C (matrixSpan σ)) (hP : P.FG) (hp : ∀ a, matrixSpanRep σ a ∈ P) :
    (B.seedLattice σ C).FG := by
  let E := (B.matrixSpanEquiv R hR σ he).toLinearMap.restrictScalars C
  refine (hP.map E).of_le (Submodule.span_le.mpr ?_)
  rintro _ ⟨a, rfl⟩
  exact ⟨matrixSpanRep σ a, hp a, rfl⟩

include hR he in
omit [N.Normal] [IsNoetherianRing C] in
theorem span_seedLattice : Submodule.span K (B.seedLattice σ C : Set (Fin B.s → K)) = ⊤ := by
  let E := B.matrixSpanEquiv R hR σ he
  let U := Submodule.span K (B.seedLattice σ C : Set (Fin B.s → K))
  have hu : Submodule.span K (range (matrixSpanRep σ)) ≤ U.comap E.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    exact Submodule.subset_span (Submodule.subset_span (mem_range_self a))
  rw [matrixSpanRep_spans] at hu
  apply top_unique
  intro v _
  obtain ⟨u,rfl⟩ := E.surjective v
  exact hu Submodule.mem_top

omit [IsNoetherianRing C] in
theorem stable_seedLattice (hr : ∀ a : N, ρ a = σ a) (g : fiberPair N) (x : Fin B.s → K)
    (hx : x ∈ B.seedLattice σ C) :
    (B.fiberAction R hR σ he ρ hz g).mulVec x ∈ B.seedLattice σ C := by
  let E := (B.fiberAction R hR σ he ρ hz g).mulVecLin.restrictScalars C
  have hu : B.seedLattice σ C ≤ (B.seedLattice σ C).comap E := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    change (B.fiberAction R hR σ he ρ hz g).mulVec (B.encodeField K (σ a)) ∈ B.seedLattice σ C
    rw [B.fiberAction_span R hR σ he ρ hz hr]
    exact Submodule.subset_span (mem_range_self _)
  exact hu hx

end ZilberPink.Coordinates.Variation.SquareSpan
