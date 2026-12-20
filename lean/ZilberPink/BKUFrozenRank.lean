import ZilberPink.GenericSlicePeriod
import ZilberPink.TRFrozen
import ZilberPink.ZFOptimum

/-!
# Independence from a single very general frozen fiber
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

theorem frozenPair_rank_swap (x u : B.X) :
    (V.frozenPair u).pointOrbitRank x = (V.frozenPair x).pointOrbitRank u := by
  let W := V.asWeighted
  letI := B.M.t1
  have hs (U T : WeightedVariation B.M V.weight) :
      (U.plus T).V.pointOrbitRank x ≤ (T.plus U).V.pointOrbitRank x := by
    have e := T.weight.trans U.weight.symm
    have h : (T.plus U).V.LocalHodgeRepresentation (U.plus T).V :=
      WeightedVariation.representation_pair (T.V.directSum_quotient_right U.V e).representation
        (T.V.directSum_quotient_left U.V e).representation
    rw [← domain_point,← domain_point]
    exact h.orbit_le (point x)
  exact le_antisymm (hs (W.freeze u) (W.freeze x)) (hs (W.freeze x) (W.freeze u))

/-- One point realizes the generic orbit rank of every member of a
countable family and avoids any countable collection of proper loci. -/
theorem exists_simultaneous_max {ι : Type} [Countable ι] {s : ι → ℕ}
    (W : ∀ i, Variation B.M (s i)) {A : Set (Subvariety B.X)}
    (hA : A.Countable) (hn : whole B.X ∉ A) :
    ∃ u ∉ locus A, V.pointOrbitRank u = V.data.a (whole B.X) ∧
      ∀ i, (W i).pointOrbitRank u = (W i).data.a (whole B.X) := by
  let D := A ∪ ⋃ i, (W i).data.special \ {whole B.X}
  have hc : D.Countable :=
    hA.union (countable_iUnion fun i =>
      ((W i).countable_special_smooth B.smooth ((W i).closedTransported B.smooth)).mono diff_subset)
  have hd : whole B.X ∉ D := by
    rintro (h | h)
    · exact hn h
    obtain ⟨i,_,hh⟩ := mem_iUnion.mp h
    exact hh rfl
  let C := (fun Z : Subvariety B.X => (Z : Set B.X)) '' D
  obtain ⟨u,hu,he⟩ := V.exists_max_outside_countable C (hc.image _) (by
    rintro _ ⟨Z,hZ,rfl⟩
    exact ⟨Z.isClosed,fun h => hd ((show Z = whole B.X from SetLike.coe_injective h) ▸ hZ)⟩)
  have hf (Z : Subvariety B.X) (hz : Z ∈ D) : u ∉ (Z : Set B.X) :=
    fun h => hu ⟨_,⟨Z,hz,rfl⟩,h⟩
  refine ⟨u,?_,he,fun i => ?_⟩
  · intro h
    obtain ⟨Z,hZ,hzu⟩ := mem_iUnion₂.mp h
    exact hf Z (.inl hZ) hzu
  letI := B.M.t1
  obtain ⟨Z,hZ,hp,he⟩ := (W i).exists_special_above B.smooth.1 (point u)
  have hw : Z = whole B.X := by
    by_contra h
    exact hf Z (.inr (mem_iUnion.mpr ⟨i,hZ,h⟩)) (hp rfl)
  subst Z
  exact ((W i).domain_point u).symm.trans ((W i).domain_eq_smooth B.smooth hp he.symm)

end Variation

end
end ZilberPink.Coordinates
