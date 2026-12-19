import ZilberPink.MJPerfect
import ZilberPink.MJCenter
import ZilberPink.MIFull

/-!
# Identification of the moving and fixed derived spaces

Under the fixed-part property every integral derived splitting
has the same two complex spaces. The moving space is the Lie
algebra of algebraic monodromy, and the fixed space is its
centralizer inside the derived Lie algebra of the generic group.
The result is independent of any choices of complement or basis.
-/

namespace ZilberPink.Coordinates.Variation

open Set EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (z : X)

include hs in
theorem monodromySpace_le_derivedSpan : V.monodromySpace z ≤ subspace (derivedSpan (V.genericGroup z)) :=
  fun _ hv => V.lie_algebraicMonodromy_le_derivedSpan hs z hv

namespace DerivedSplit

variable {V hs z} (D : V.DerivedSplit hs z)

theorem fixed_le_centralizer : D.F.space ≤ subspace (V.monodromyCentralizer z) := by
  intro v hv A ha
  exact D.fixed.commute_of_period_zero (subspace_matrixSpace D.F.space).symm D.zero A ha (unpack v)
    (by rwa [mem_matrixSpace, pack_unpack])

private theorem bracket_mem_moving {A B : Mat r} (ha : A ∈ lie (V.algebraicMonodromy z))
    (hb : B ∈ lie (V.algebraicMonodromy z)) : pack (A * B - B * A) ∈ D.E.space := by
  have hm : pack B ∈ D.E.space ⊔ D.F.space := by
    rw [D.full, mem_subspace, unpack_pack]
    exact V.lie_algebraicMonodromy_le_derivedSpan hs z hb
  obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp hm
  have he' : B = unpack u + unpack v := (unpack_pack B).symm.trans (congrArg unpack he.symm)
  have hc : Commute A (unpack v) := (D.fixed_le_centralizer hv) A ha
  have hb' : A * B - B * A = A * unpack u - unpack u * A := by
    rw [he', mul_add, add_mul, hc.eq]
    abel
  rw [hb']
  exact D.moving.based_monodromy_bracket_mem (subspace_matrixSpace D.E.space).symm ha
    (by rwa [mem_matrixSpace, pack_unpack])

theorem monodromy_le_moving (h : M.FixedPart) : V.monodromySpace z ≤ D.E.space := by
  have hl : lieSpace (V.rational_algebraicMonodromy z) ≤ matrixSpace D.E.space := by
    rw [← V.algebraicMonodromy_perfect hs z h]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨A, ha, B, hb, rfl⟩
    exact D.bracket_mem_moving ha hb
  intro v hv
  have he := hl (show unpack v ∈ lieSpace (V.rational_algebraicMonodromy z) from hv)
  rwa [mem_matrixSpace, pack_unpack] at he

theorem moving_eq_monodromy (h : M.FixedPart) : D.E.space = V.monodromySpace z := by
  have hm := D.monodromy_le_moving h
  obtain ⟨s, E, he, ⟨A⟩⟩ := V.exists_monodromySubsystem hs z (V.normalMonodromy_of_fixedPart z h)
  obtain ⟨t, F, _, hd, hu, ⟨B⟩⟩ := A.exists_complement D.moving z (fun _ => rfl) (he.le.trans hm)
  have hf : F.space ≤ D.E.space := le_sup_right.trans hu.le
  have hf' : F.space ≤ subspace (derivedSpan (V.genericGroup z)) := hf.trans (le_sup_left.trans D.full.le)
  have hg : F.space ≤ lieSubspace (V.rational_genericGroup hs z) :=
    fun _ hv => (V.rational_genericGroup hs z).derivedSpan_le (hf' hv)
  have hz := B.period_zero_of_disjoint h hg (he ▸ hd)
  have hk : F.space ≤ D.F.space := (maximal_fixed_isGreatest hs D.maximal).2 ⟨hf', t, F, B, rfl, hz⟩
  have hbot : F.space = ⊥ := bot_unique (fun _ hv => Submodule.disjoint_def.mp D.disjoint _ (hf hv) (hk hv))
  rwa [he, hbot, sup_bot_eq, eq_comm] at hu

theorem fixed_eq_centralizer (h : M.FixedPart) :
    D.F.space = subspace (derivedSpan (V.genericGroup z) ⊓ V.monodromyCentralizer z) := by
  refine le_antisymm (fun _ hv => ⟨(le_sup_right.trans D.full.le) hv, D.fixed_le_centralizer hv⟩) ?_
  intro v hv
  have hm : v ∈ D.E.space ⊔ D.F.space := D.full.ge hv.1
  obtain ⟨u, hu, w, hw, he⟩ := Submodule.mem_sup.mp hm
  have hc : u ∈ subspace (V.monodromyCentralizer z) := by
    rw [eq_sub_iff_add_eq.mpr he]
    exact (subspace (V.monodromyCentralizer z)).sub_mem hv.2 (D.fixed_le_centralizer hw)
  rw [D.moving_eq_monodromy h] at hu
  have hz : unpack u = 0 := Submodule.disjoint_def.mp (V.disjoint_monodromyCentralizer z hs h) _ hu hc
  have hz' : u = 0 := (unpackEquiv r).injective (hz.trans (map_zero (unpackEquiv r)).symm)
  rwa [← he, hz', zero_add]

theorem moving_full_monodromy (h : M.FixedPart) :
    lieSpace (D.moving.variation.rational_algebraicMonodromy z) =
      lieSpace (D.moving.variation.rational_genericGroup hs z) := by
  obtain ⟨S⟩ := V.exists_monodromySplit hs z h
  exact D.moving.full_monodromy_of_commute (D.moving_eq_monodromy h) S.actions_eq

end DerivedSplit

theorem largestFixed_derived_eq_centralizer (h : M.FixedPart) :
    (V.based hs z).endomorphisms.largestFixed (subspace (derivedSpan (V.genericGroup z))) =
      subspace (derivedSpan (V.genericGroup z) ⊓ V.monodromyCentralizer z) := by
  obtain ⟨D⟩ := V.exists_derivedSplit hs z
  exact D.fixed_eq_largest.symm.trans (D.fixed_eq_centralizer h)

end ZilberPink.Coordinates.Variation
