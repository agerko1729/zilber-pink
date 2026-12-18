import ZilberPink.BoundedOrbits
import ZilberPink.CompactCurve
import ZilberPink.CopyOrbit
import ZilberPink.LocalTensors

/-!
# Bounded tensor orbits on a compact smooth base

Near each point, a finite set of tensors in one marking suffices
to represent every bounded orbit locus meeting the neighborhood.
A finite subcover gives finiteness of all the loci. The argument
does not require a closedness or component hypothesis.
-/

namespace ZilberPink.Coordinates

open Filter Set Tensor
open scoped Topology

namespace Twist

/-- The twisted pairing agrees with the original tensor pairing
when the first argument has only even total weights. -/
theorem pairing_proj {r m k : ℕ} {w : ℤ} (Q : Matrix (Fin r) (Fin r) ℚ)
    {v : Word r m k → ℂ} (hv : Supported w v) (u : Word r m k → ℂ) :
    pairing (liftRep m k w Q) (proj m k w v) (proj m k w u) = pair m k Q v u := by
  rw [pairing_eq_dotProduct, map_liftRep, rep_mulVec]
  apply sum_idx m k w (fun s => v s * (rho m k (Q.map (algebraMap ℚ ℂ))).mulVec u s)
  exact fun s h => hv s (left_ne_zero_of_mul h)

end Twist

namespace Variation

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {x i : X}

/-- All bounded orbit loci meeting a sufficiently small classical
neighborhood have representatives in one finite set, in any given
marking at its center. -/
theorem finite_boundedOrbits_near (hs : M.SmoothOfDim d) (m k K : ℕ) (hi : x ∈ V.patch i) :
    ∃ F : Finset (Word r m k → ℂ), M.Near x (fun y =>
      ∀ A ∈ V.boundedOrbits m k K, y ∈ A → ∃ u ∈ F, V.orbitLocus i u = A) := by
  obtain ⟨L⟩ := hs.exists_local_plot x
  have hi' : L.g 0 ∈ V.patch i := L.center.symm ▸ hi
  obtain ⟨F, hF⟩ := V.finite_balanced_near L.plot hi' m k K
  refine ⟨F, L.near_of_eventually ?_⟩
  filter_upwards [hF, L.plot.eventually_of_near (V.openPatch i _ hi')] with t ht hp
  rintro _ ⟨j, v, hv, hsupp, hK, rfl⟩ hy
  obtain ⟨u, hu, hb⟩ := (V.mem_orbitLocus_iff hp).mp hy
  refine ⟨u, ht u (integral_of_copy hv hu) hb ?_, V.orbitLocus_copy hu⟩
  rw [pair_of_copy hu, ← Twist.pairing_proj (V.Q j) hsupp v]
  exact hK

/-- For fixed tensor degrees and pairing bound on a compact smooth
base there are only finitely many distinct orbit loci. -/
theorem finite_boundedOrbits_of_compact (hs : M.SmoothOfDim d) (hk : M.ClassicallyCompact)
    (m k K : ℕ) : (V.boundedOrbits m k K).Finite := by
  choose F hF using fun x => V.finite_boundedOrbits_near hs m k K (V.covers x)
  let T := fun x => V.orbitLocus x '' (↑(F x) : Set (Word r m k → ℂ))
  let U := fun x => {y | ∀ A ∈ V.boundedOrbits m k K, y ∈ A → A ∈ T x}
  obtain ⟨S, hS⟩ := hk U hF
  have hT : (⋃ x ∈ S, T x).Finite :=
    S.finite_toSet.biUnion fun x _ => (F x).finite_toSet.image _
  apply (hT.insert ∅).subset
  intro A hA
  rcases A.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · exact Or.inl he
  obtain ⟨y, hy, hxy⟩ := hS x
  exact Or.inr (mem_iUnion₂.mpr ⟨y, hy, hxy A hA hx⟩)

end Variation
end ZilberPink.Coordinates
