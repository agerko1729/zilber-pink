import ZilberPink.EAMaximal
import ZilberPink.FFStationary

/-!
# A largest period-rank-zero subsystem space

In the given flat markings the sum of two such spaces again
carries a locally constant restricted torus action. The
spaces may overlap, and the polarization matrix is
not required to be the same in different markings.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] {n r s t : ℕ} {M : ProjectiveModel X n} {V : Variation M r}
    {U T S : Submodule ℂ (Vec r)}

private theorem maps_sup (f : Vec r → Vec r) (ha : ∀ u v, f (u + v) = f u + f v)
    (hU : MapsTo f U U) (hT : MapsTo f T T) : MapsTo f (↑(U ⊔ T)) (↑(U ⊔ T)) := by
  intro v hv
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
  rw [ha]
  exact Submodule.mem_sup.mpr ⟨_, hU hu, _, hT hw, rfl⟩

theorem FixedSpaceConditions.sup (h : V.FixedSpaceConditions U) (k : V.FixedSpaceConditions T) :
    V.FixedSpaceConditions (U ⊔ T) := by
  constructor
  · intro σ v hv
    apply maps_sup (fun v => σ ∘ v) _ (fun u hu => h.rational σ u hu) (fun u hu => k.rational σ u hu) hv
    exact fun u w => funext fun i => map_add σ (u i) (w i)
  · intro i j x hi hj
    exact maps_sup _ (Matrix.mulVec_add _) (h.invariant i j x hi hj) (k.invariant i j x hi hj)
  · intro i x hi z hz
    exact maps_sup _ (Matrix.mulVec_add _) (h.torus i x hi z hz) (k.torus i x hi z hz)
  · intro i x hi
    refine ((h.local_eq i x hi).and (k.local_eq i x hi)).mono ?_
    rintro y ⟨hu, ht⟩ z hz v hv
    obtain ⟨u, hu', w, hw, rfl⟩ := Submodule.mem_sup.mp hv
    rw [Matrix.mulVec_add, Matrix.mulVec_add, hu z hz u hu', ht z hz w hw]

variable [IrreducibleSpace X] (hs : M.Smooth)

include hs in
theorem Subsystem.exists_fixed_sum {E : IntegralEmbedding r s} {F : IntegralEmbedding r t}
    (D : V.Subsystem E) (H : V.Subsystem F) (hD : D.variation.data.p (whole X) = 0)
    (hH : H.variation.data.p (whole X) = 0) :
    ∃ (u : ℕ) (K : IntegralEmbedding r u) (L : V.Subsystem K),
      K.space = E.space ⊔ F.space ∧ L.variation.data.p (whole X) = 0 :=
  ((D.fixedSpaceConditions hs hD).sup (H.fixedSpaceConditions hs hH)).exists_subsystem D.weight

include hs in
theorem fixedSpaces_sup (hT : T ∈ V.fixedSpaces U) (hS : S ∈ V.fixedSpaces U) : T ⊔ S ∈ V.fixedSpaces U := by
  obtain ⟨ht, _, E, D, rfl, hD⟩ := hT
  obtain ⟨hk, _, F, H, rfl, hH⟩ := hS
  exact ⟨sup_le ht hk, Subsystem.exists_fixed_sum hs D H hD hH⟩

include hs in
theorem maximal_fixed_isGreatest (hT : T ∈ maximalMembers (V.fixedSpaces U)) :
    IsGreatest (V.fixedSpaces U) T := by
  refine ⟨hT.1, fun S hS => ?_⟩
  have he : T = T ⊔ S :=
    le_sup_left.eq_or_lt.resolve_right (hT.2 _ (fixedSpaces_sup hs hT.1 hS))
  exact he.symm ▸ le_sup_right

variable (V U)

include hs in
theorem exists_greatest_fixed (hw : V.weight = 0) : ∃ T, IsGreatest (V.fixedSpaces U) T := by
  obtain ⟨T, hT⟩ := V.exists_maximal_fixed hw U
  exact ⟨T, maximal_fixed_isGreatest hs hT⟩

/-- The space is canonical in the specified markings, independently
of a choice of lattice basis or of a maximal element. -/
noncomputable def largestFixed : Submodule ℂ (Vec r) := sSup (V.fixedSpaces U)

include hs in
theorem largestFixed_isGreatest (hw : V.weight = 0) : IsGreatest (V.fixedSpaces U) (V.largestFixed U) := by
  obtain ⟨T, hT⟩ := V.exists_greatest_fixed U hs hw
  have he : V.largestFixed U = T := le_antisymm (sSup_le hT.2) (le_sSup hT.1)
  rwa [he]

include hs in
theorem maximalMembers_fixedSpaces (hw : V.weight = 0) :
    maximalMembers (V.fixedSpaces U) = {V.largestFixed U} := by
  have hg := V.largestFixed_isGreatest U hs hw
  apply Subset.antisymm
  · exact fun _ hS => (maximal_fixed_isGreatest hs hS).unique hg
  · exact singleton_subset_iff.mpr ⟨hg.1, fun _ ht => not_lt_of_ge (hg.2 ht)⟩

end ZilberPink.Coordinates.Variation
