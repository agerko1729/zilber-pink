import ZilberPink.MDMonodromy
import ZilberPink.MAInvariant
import ZilberPink.MOSplit

/-!
# Perfection of the monodromy Lie algebra

The generic Lie algebra splits into the monodromy Lie
algebra and a commuting ideal. Since the monodromy Lie
algebra lies in the derived algebra, it is itself spanned
by brackets of monodromy Lie elements.
-/

namespace ZilberPink.Coordinates.Variation

open Set EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}

theorem Subsystem.based_generic_bracket_mem {E : IntegralEmbedding (r * r) s}
    (D : (V.based hs z).endomorphisms.Subsystem E) {A T : Mat r}
    (ha : A ∈ lie (V.genericGroup z)) (ht : pack T ∈ E.space) :
    pack (A * T - T * A) ∈ E.space := by
  have he := (subspace_matrixSpace E.space).symm
  exact commutator_mem_of_lie_normalizer (lieSpace_mono (V.rational_genericGroup hs z)
    (rational_normalizer (IntegralEmbedding.rational_matrixSpace he)) (D.based_genericGroup_le_normalizer he) ha) ht

namespace MonodromySplit

variable (D : V.MonodromySplit hs z)

theorem decompose {A : Mat r} (ha : A ∈ lie (V.genericGroup z)) :
    ∃ B ∈ lie (V.algebraicMonodromy z), ∃ C ∈ matrixSpace D.F.space, A = B + C := by
  have hm : pack A ∈ D.E.space ⊔ D.F.space := by
    rw [D.full, pack_mem_lieSubspace]
    exact ha
  obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp hm
  rw [D.monodromy] at hu
  exact ⟨unpack u, hu, unpack v, by rwa [mem_matrixSpace, pack_unpack],
    (unpack_pack A).symm.trans (congrArg unpack he.symm)⟩

theorem derivedSpan_le :
    derivedSpan (V.genericGroup z) ≤ derivedSpan (V.algebraicMonodromy z) ⊔ matrixSpace D.F.space := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨A, ha, B, hb, rfl⟩
  obtain ⟨A₁, hA₁, A₂, hA₂, rfl⟩ := D.decompose ha
  obtain ⟨B₁, hB₁, B₂, hB₂, rfl⟩ := D.decompose hb
  have ha' : A₂ ∈ lie (V.genericGroup z) := (pack_mem_lieSubspace _).mp ((le_sup_right.trans D.full.le) hA₂)
  refine Submodule.mem_sup.mpr ⟨_, bracket_mem_derivedSpan hA₁ hB₁, A₂ * B₂ - B₂ * A₂,
    D.fixed.based_generic_bracket_mem ha' hB₂, ?_⟩
  simp only [add_mul, mul_add, (D.commute hA₁ hB₂).eq, (D.commute hB₁ hA₂).eq]
  abel

include D in
theorem perfect : derivedSpan (V.algebraicMonodromy z) = lieSpace (V.rational_algebraicMonodromy z) := by
  have h := (V.rational_algebraicMonodromy z).derivedSpan_le
  refine le_antisymm h (fun T ht => ?_)
  obtain ⟨A, ha, B, hb, he⟩ := Submodule.mem_sup.mp (D.derivedSpan_le (V.lie_algebraicMonodromy_le_derivedSpan hs z ht))
  have hm : pack B ∈ D.E.space := by
    rw [D.monodromy, monodromySpace, pack_mem_lieSubspace, eq_sub_iff_add_eq'.mpr he]
    exact (lieSpace (V.rational_algebraicMonodromy z)).sub_mem ht (h ha)
  have hz := Submodule.disjoint_def.mp D.disjoint _ hm hb
  have hz' : B = 0 := (unpackEquiv r).symm.injective (hz.trans (map_zero (unpackEquiv r).symm).symm)
  rwa [← he, hz', add_zero]

end MonodromySplit

theorem algebraicMonodromy_perfect (V : Variation M r) (hs : M.Smooth) (z : X) (h : M.FixedPart) :
    derivedSpan (V.algebraicMonodromy z) = lieSpace (V.rational_algebraicMonodromy z) := by
  obtain ⟨D⟩ := V.exists_monodromySplit hs z h
  exact D.perfect

end ZilberPink.Coordinates.Variation
