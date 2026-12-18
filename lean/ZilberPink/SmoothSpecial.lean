import ZilberPink.CountableOptima
import ZilberPink.SmoothGroupPath
import ZilberPink.TensorComplexity

/-!
# Special subvarieties on a smooth base

Paths inside each subvariety compare its point groups with any group
of maximal dimension. This gives the component criterion without an
analytic cover of the full subvariety. The countability results use
Zariski closedness of the transported loci. The finiteness criterion
also uses finiteness for each fixed tensor bound.
-/

namespace ZilberPink.Coordinates

open Set Tensor Twist

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
  {Z Y : Subvariety X} {A : Set X}

/-- Maximality in a transported containment locus implies specialness. -/
theorem maximal_transported_special_smooth (hs : M.Smooth)
    (i : X) (G : Set (Mat r)) :
    maximalMembers (inside (V.transported i G)) ⊆ V.data.special := by
  rintro Z ⟨hz, hmax⟩ Y hlt he
  obtain ⟨x, hx, hm⟩ := (V.group_isGreatest Z).1
  have hY := V.subset_transported_of_max_smooth hs (hlt.le hx) (V.covers x) (hm.trans he.symm)
  exact hmax Y (hY.trans (V.transported_subset_of_mem (V.covers x) (hz hx))) hlt

/-- A point of maximal group dimension supplies a reference locus. No closedness
of the locus is needed for the maximality test. -/
theorem special_iff_maximal_transported_smooth (hs : M.Smooth)
    {i x : X} (hx : x ∈ (Z : Set X)) (hi : x ∈ V.patch i)
    (hm : V.dimPointLie x = V.data.g Z) :
    Z ∈ V.data.special ↔ Z ∈ maximalMembers (inside (V.transported i (V.markedGroup i x))) := by
  constructor
  · intro hz
    refine ⟨V.subset_transported_of_max_smooth hs hx hi hm, fun Y hy hlt => ?_⟩
    obtain ⟨y, hyY, he⟩ := (V.group_isGreatest Y).1
    have h := V.transported_rank (V.markedGroup_rational hi) (hy hyY)
    change V.dimPointLie y ≤ Module.finrank ℂ (V.chartLieSpace hi) at h
    rw [← V.chart_finrank] at h
    exact hz Y hlt (le_antisymm (he.symm.le.trans (h.trans hm.le)) (V.group_mono hlt.le))
  · exact fun hz => V.maximal_transported_special_smooth hs i _ hz

theorem special_iff_exists_maximal_transported_smooth (hs : M.Smooth) :
    Z ∈ V.data.special ↔ ∃ i x, x ∈ V.patch i ∧
      Z ∈ maximalMembers (inside (V.transported i (V.markedGroup i x))) := by
  constructor
  · intro hz
    obtain ⟨x, hx, hm⟩ := (V.group_isGreatest Z).1
    exact ⟨x, x, V.covers x, (V.special_iff_maximal_transported_smooth hs hx (V.covers x) hm).mp hz⟩
  · rintro ⟨i, x, _, hz⟩
    exact V.maximal_transported_special_smooth hs i _ hz

theorem countable_special_smooth (hs : M.Smooth)
    (hV : V.ClosedTransported) : V.data.special.Countable := by
  letI := M.noetherian
  let S := {A : Set X | ∃ i x, x ∈ V.patch i ∧ A = V.transported i (V.markedGroup i x)}
  have h : (⋃ A ∈ S, maximalMembers (inside A)).Countable := by
    apply V.countable_transported.biUnion
    rintro _ ⟨i, x, hx, rfl⟩
    exact (finite_maximalMembers_inside (hV i x hx)).countable
  apply h.mono
  intro Z hz
  obtain ⟨i, x, hx, hm⟩ := (V.special_iff_exists_maximal_transported_smooth hs).mp hz
  exact mem_iUnion₂.mpr ⟨V.transported i (V.markedGroup i x), ⟨i, x, hx, rfl⟩, hm⟩

theorem optimum_maximal_of_group_eq_smooth (hs : M.Smooth) (hz : Z ∈ optima V.data.e (inside A))
    (hle : Z ≤ Y) (hg : V.data.g Z = V.data.g Y) :
    Z ∈ maximalMembers (inside (A ∩ (Y : Set X))) := by
  refine ⟨fun _ hx => ⟨hz.1 hx, hle hx⟩, fun W hw hlt => ?_⟩
  have ha := V.domain_eq_smooth hs hle hg
  have haw := V.domain_mono (show W ≤ Y from fun _ hx => (hw hx).2)
  have hd := sdim_strictMono hs.1 hlt
  have he := hz.2 W (fun _ hx => (hw hx).1) hlt
  change V.data.a Z - sdim Z < V.data.a W - sdim W at he
  omega

/-- Every optimum is maximal in the intersection with a special subvariety
of the same generic group dimension. -/
theorem optimum_component_smooth (hs : M.Smooth) (hz : Z ∈ optima V.data.e (inside A)) :
    ∃ Y ∈ V.data.special, V.data.g Y = V.data.g Z ∧
      Z ∈ maximalMembers (inside (A ∩ (Y : Set X))) := by
  obtain ⟨Y, hy, hle, hg⟩ := V.exists_special_above hs.1 Z
  exact ⟨Y, hy, hg, V.optimum_maximal_of_group_eq_smooth hs hz hle hg.symm⟩

theorem countable_optima_of_countable_special_smooth (hs : M.Smooth)
    (hsp : V.data.special.Countable) (hA : IsClosed A) : (optima V.data.e (inside A)).Countable := by
  letI := M.noetherian
  have h : (⋃ Y ∈ V.data.special, maximalMembers (inside (A ∩ (Y : Set X)))).Countable :=
    hsp.biUnion fun Y _ => (finite_maximalMembers_inside (hA.inter Y.isClosed)).countable
  apply h.mono
  intro Z hz
  obtain ⟨Y, hy, _, hm⟩ := V.optimum_component_smooth hs hz
  exact mem_iUnion₂.mpr ⟨Y, hy, hm⟩

theorem countable_optima_smooth (hs : M.Smooth)
    (hV : V.ClosedTransported) (hA : IsClosed A) : (optima V.data.e (inside A)).Countable :=
  V.countable_optima_of_countable_special_smooth hs (V.countable_special_smooth hs hV) hA

theorem finite_small_special_smooth (hs : M.Smooth)
    (hg : V.ClosedTransported) (N : ℕ)
    (hf : ∀ m ≤ N, ∀ k ≤ N, (V.boundedOrbits m k N).Finite) :
    (V.data.special ∩ V.smallDetector N).Finite := by
  letI := M.noetherian
  let W := ⋃ m ∈ Iic N, ⋃ k ∈ Iic N, V.boundedOrbits m k N
  have hw : W.Finite := (finite_Iic N).biUnion (fun m hm =>
    (finite_Iic N).biUnion (fun k hk => hf m hm k hk))
  let D := {S ∈ W | IsClosed S}
  have he : (⋃ S ∈ D, maximalMembers (inside S)).Finite :=
    (hw.subset (show D ⊆ W from fun _ h => h.1)).biUnion
      (fun _ hS => finite_maximalMembers_inside hS.2)
  apply he.subset
  rintro Z ⟨hz, x, hx, hmax, i, hi, b, hm, hk, hK⟩
  let S := V.transported i (V.markedGroup i x)
  have hS : S ∈ V.boundedOrbits b.m b.k N :=
    ⟨i, b.v, b.integral, supported_of_balanced (V.polarized _ _ hi).basis
      (V.balanced_detector hi b), hK, V.transported_eq_orbitLocus hi b⟩
  have hD : S ∈ D :=
    ⟨mem_iUnion₂.mpr ⟨b.m, hm, mem_iUnion₂.mpr ⟨b.k, hk, hS⟩⟩, hg _ _ hi⟩
  exact mem_iUnion₂.mpr ⟨S, hD, (V.special_iff_maximal_transported_smooth hs hx hi hmax).mp hz⟩

theorem conclusion_iff_boundedMaxima_smooth (hs : M.Smooth) (hg : V.ClosedTransported)
    (hf : ∀ m k N, (V.boundedOrbits m k N).Finite) (A : Set X) :
    LocusConclusion V.data A ↔ V.BoundedMaxima A := by
  constructor
  · exact fun h => V.bounded_of_finite (h.1.1.union h.2.1)
  · rintro ⟨N, hN⟩
    have hb := V.finite_small_special_smooth hs hg N (fun m _ k _ => hf m k N)
    constructor
    · apply finiteLocus_of_finite_max hs.1
      exact hb.subset fun _ h => ⟨h.1.1, hN (Or.inl h)⟩
    · apply finiteLocus_of_finite_max hs.1
      exact hb.subset fun _ h => ⟨h.1.elim And.left And.left, hN (Or.inr h)⟩

/-- Assuming the bounded class property for the tensor variations,
the two finiteness conclusions are equivalent to one detector bound. -/
theorem conclusion_iff_of_boundedComponents_smooth (hs : M.Smooth)
    (h : ∀ m k, (V.tensorVariation m k).HasBoundedComponents) (A : Set X) :
    LocusConclusion V.data A ↔ V.BoundedMaxima A :=
  V.conclusion_iff_boundedMaxima_smooth hs
    (V.closedTransported_of_tensorOrbits (V.closedTensorOrbits_of_boundedComponents h))
    (fun m k N => V.finite_boundedOrbits (h m k) N) A

theorem conclusion_iff_boundedMaxima_of_weight_zero (hs : M.Smooth)
    (h : ∀ s (W : Variation M s), W.weight = 0 → W.HasBoundedComponents) (A : Set X) :
    LocusConclusion V.data A ↔ V.BoundedMaxima A :=
  V.conclusion_iff_of_boundedComponents_smooth hs (fun m k => h _ (V.tensorVariation m k) rfl) A

end Variation

/-- The bounded class property in weight zero reduces strong finiteness
to bounds for the detectors of maximal members, input by input. -/
theorem strongFiniteness_iff_maximalDetectorBound_of_weight_zero
    (h : ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
      (M : ProjectiveModel X n), M.Smooth → ∀ r (V : Variation M r),
        V.weight = 0 → V.HasBoundedComponents) :
    StrongFiniteness ↔ MaximalDetectorBound := by
  refine ⟨maximalDetectorBound_of_strongFiniteness, ?_⟩
  intro hb X _ _ n M hs r V A hA
  exact (V.conclusion_iff_boundedMaxima_of_weight_zero hs (h X n M hs) A).mpr (hb X n M hs r V A hA)

end ZilberPink.Coordinates
