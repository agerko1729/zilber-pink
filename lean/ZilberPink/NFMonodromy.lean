import ZilberPink.NFFinite
import ZilberPink.MJDerived
import ZilberPink.MOConclusion

/-!
# Monodromy and the moving derived variation

The Lie algebra of algebraic monodromy is a perfect ideal
in the generic derived Lie algebra. Every moving summand
of a derived splitting realizes it on a saturated lattice.
-/

namespace ZilberPink.Coordinates

open Set EndHodge

theorem noncompactFixedPart : NoncompactFixedPart :=
  fun _ _ _ _ M hs _ => M.fixedPart hs

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (z : X)

include hs in
theorem normalMonodromy_smooth : V.NormalMonodromy z := V.normalMonodromy_of_fixedPart z (M.fixedPart hs)

include hs in
theorem monodromy_ideal :
    lieSpace (V.rational_algebraicMonodromy z) ≤ derivedSpan (V.genericGroup z) ∧
      (∀ A ∈ lie (V.genericGroup z), ∀ T ∈ lie (V.algebraicMonodromy z),
        A * T - T * A ∈ lie (V.algebraicMonodromy z)) ∧
      derivedSpan (V.algebraicMonodromy z) = lieSpace (V.rational_algebraicMonodromy z) :=
  ⟨V.lie_algebraicMonodromy_le_derivedSpan hs z,
    fun _ ha _ ht => V.monodromy_bracket_mem z (V.normalMonodromy_smooth hs z) ha ht,
    V.algebraicMonodromy_perfect hs z (M.fixedPart hs)⟩

theorem exists_monodromySplit_smooth : Nonempty (V.MonodromySplit hs z) :=
  V.exists_monodromySplit hs z (M.fixedPart hs)

theorem DerivedSplit.identified {V : Variation M r} {hs : M.Smooth} {z : X} (D : V.DerivedSplit hs z) :
    D.E.space = V.monodromySpace z ∧
      D.F.space = subspace (derivedSpan (V.genericGroup z) ⊓ V.monodromyCentralizer z) ∧
      D.moving.variation.FullMonodromyLie hs z :=
  ⟨D.moving_eq_monodromy (M.fixedPart hs), D.fixed_eq_centralizer (M.fixedPart hs),
    D.moving_full_monodromy (M.fixedPart hs)⟩

include hs in
theorem spread_of_small_monodromy (hd : V.monodromyDimension z ≤ 3) : V.OrbitSpreadLE univ 1 := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth hs z
  exact D.spread (D.moving.variation.domain_le_one_low_rank (D.rank_eq.le.trans hd) _)

include hs in
theorem numerical_of_small_monodromy {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hd : V.monodromyDimension z ≤ 3) : V.FiniteOptima ∧ V.chosenImageNumerical hΓ = ∅ := by
  have ha := V.spread_of_small_monodromy hs z hd
  refine ⟨V.finiteOptima_of_orbitSpread ha, ?_⟩
  rw [V.chosenImageNumerical_eq, V.imageNumerical_empty_of_spread hs ha]

end Variation

theorem FullLieArithmetic.represented (h : FullLieArithmetic) : RepresentedInputs := by
  intro X _ _ n M hs r V _ _ _ _
  let z := Classical.arbitrary X
  obtain ⟨D⟩ := V.exists_derivedSplit hs z
  exact Or.inl ⟨z, D, fun hr _ ha => h X n M hs D.moving.weighted z D.identified.2.2 hr ha⟩

theorem arithmeticFiniteness_of_fullMonodromy (hm : FullLieArithmetic)
    (hg : NoncompactGeometry) : ArithmeticFiniteness :=
  arithmeticFiniteness_of_represented hm.represented hg

end ZilberPink.Coordinates
