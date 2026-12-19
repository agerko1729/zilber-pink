import ZilberPink.MOSplit
import ZilberPink.EAFinite
import ZilberPink.FFComposition

/-!
# Small monodromy and arbitrary lattice rank

On a compact base a monodromy Lie algebra of dimension
at most three suffices, regardless of the size of the
fixed part or the original lattice rank.
-/

namespace ZilberPink.Coordinates.Variation

open Set Module

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {x : X}

noncomputable def monodromyDimension (V : Variation M r) (x : X) : ℕ :=
  finrank ℂ (lieSpace (V.rational_algebraicMonodromy x))

namespace MonodromySplit

variable (D : V.MonodromySplit hs x)

theorem rank_eq : D.s = V.monodromyDimension x := by
  rw [← D.E.finrank_space, D.monodromy]
  let f := EndHodge.unpackEquiv r
  let U := lieSpace (V.rational_algebraicMonodromy x)
  change finrank ℂ (U.comap f.toLinearMap) = finrank ℂ U
  rw [Submodule.comap_equiv_eq_map_symm]
  exact f.symm.finrank_map_eq U

theorem spread {k : ℤ} (h : D.moving.variation.data.a (whole X) ≤ k) : V.OrbitSpreadLE univ k := by
  letI := M.t1
  have he (y : X) : D.joint.V.pointOrbitRank y = V.pointOrbitRank y := by
    simpa only [domain_point] using D.orbit (point y)
  have hk : D.joint.V.OrbitSpreadLE univ k :=
    D.moving.variation.spread_of_constant_summand D.fixed.variation rfl hs D.zero h
  intro y hy z hz
  rw [← he y, ← he z]
  exact hk y hy z hz

theorem small {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (h : D.moving.variation.data.a (whole X) ≤ 1) :
    V.FiniteOptima ∧ V.chosenImageNumerical hΓ = ∅ ∧
      (V.DomainLevel hs z Γ → M.ClassicallyCompact → V.ChosenConclusion hΓ (V.hodgeSingular hΓ)) := by
  have ha := D.spread h
  refine ⟨V.finiteOptima_of_orbitSpread ha, ?_, fun hl hk => V.domainConclusion_compact_of_spread hs hΓ hl hk ha⟩
  rw [V.chosenImageNumerical_eq, V.imageNumerical_empty_of_spread hs ha]

end MonodromySplit

variable (V hs) {z : X} {Γ : Subgroup (RationalChange r)}

theorem domainConclusion_compact_of_small_monodromy (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ) (hk : M.ClassicallyCompact) (hd : V.monodromyDimension z ≤ 3) :
    V.FiniteOptima ∧ V.chosenImageNumerical hΓ = ∅ ∧ V.ChosenConclusion hΓ (V.hodgeSingular hΓ) := by
  obtain ⟨D⟩ := V.exists_monodromySplit_compact hs z hk
  have ha := D.moving.variation.domain_le_one_low_rank (D.rank_eq.le.trans hd) (whole X)
  obtain ⟨hf, he, hc⟩ := D.small hΓ ha
  exact ⟨hf, he, hc hl hk⟩

end ZilberPink.Coordinates.Variation
