import ZilberPink.EAAdjoint
import ZilberPink.EAReduced
import ZilberPink.FFLargest
import ZilberPink.AVComplement
import ZilberPink.AVOriginal
import ZilberPink.FFCombined

/-!
# Splitting the integral derived variation

The fixed subsystem is chosen by maximality among integral
subsystems of period rank zero. The remainder is realized
by the polarization-orthogonal space. No identification with
the Lie algebra of algebraic monodromy is made here.
-/

namespace ZilberPink.Coordinates.Variation

open EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (z : X)

/-- Each summand has a saturated lattice. Their sum is
required to fill the derived space over the complex numbers. -/
structure DerivedSplit where
  s : ℕ
  t : ℕ
  E : IntegralEmbedding (r * r) s
  F : IntegralEmbedding (r * r) t
  moving : (V.based hs z).endomorphisms.Subsystem E
  fixed : (V.based hs z).endomorphisms.Subsystem F
  disjoint : Disjoint E.space F.space
  full : E.space ⊔ F.space = subspace (derivedSpan (V.genericGroup z))
  zero : fixed.variation.data.p (whole X) = 0
  maximal : F.space ∈ maximalMembers
    ((V.based hs z).endomorphisms.fixedSpaces (subspace (derivedSpan (V.genericGroup z))))

theorem exists_derivedSplit : Nonempty (V.DerivedSplit hs z) := by
  let W := (V.based hs z).endomorphisms
  let U := subspace (derivedSpan (V.genericGroup z))
  obtain ⟨s, E, he, ⟨D⟩⟩ := V.exists_derivedSubsystem hs z
  obtain ⟨F, hF⟩ := W.exists_maximal_fixed rfl U
  obtain ⟨t, K, B, hk, hp⟩ := hF.1.2
  subst F
  obtain ⟨u, A, _, hd, hu, ⟨H⟩⟩ := B.exists_complement D z (fun _ => rfl) (hF.1.1.trans he.ge)
  exact ⟨⟨u, t, A, K, H, B, hd.symm, (sup_comm _ _).trans (hu.trans he), hp, hF⟩⟩

namespace DerivedSplit

variable {V hs z} (D : V.DerivedSplit hs z)

theorem fixed_eq_largest :
    D.F.space = (V.based hs z).endomorphisms.largestFixed (subspace (derivedSpan (V.genericGroup z))) := by
  have h := D.maximal
  rw [(V.based hs z).endomorphisms.maximalMembers_fixedSpaces _ hs rfl] at h
  exact h

theorem reduced : D.moving.variation.NoFixedSubsystem :=
  reduced_of_disjoint D.maximal D.moving (le_sup_left.trans D.full.le) D.disjoint.symm

theorem moving_eq_zero (h : D.moving.variation.data.p (whole X) = 0) : D.s = 0 :=
  fixed_disjoint_zero D.maximal D.moving (le_sup_left.trans D.full.le) D.disjoint.symm h

noncomputable def joint : WeightedVariation M 0 := D.moving.weighted.plus D.fixed.weighted

theorem orbit (Z : Subvariety X) : D.joint.V.data.a Z = V.data.a Z := by
  have hc := V.capturesBrackets_of_derived hs z D.full.ge
  exact ((V.based hs z).orbit_subsystems D.moving D.fixed D.disjoint hc Z).trans
    (congrArg (fun d => d.a Z) (V.based_data hs z))

theorem special : D.joint.V.data.special = V.data.special :=
  D.joint.V.special_eq_of_orbit_shift hs (c := 0) fun Z => (D.orbit Z).trans (add_zero _).symm

theorem defect : D.joint.V.data.e = V.data.e := funext fun Z => congrArg (· - sdim Z) (D.orbit Z)

theorem finiteOptima_iff : D.joint.V.FiniteOptima ↔ V.FiniteOptima := by
  unfold FiniteOptima
  rw [D.defect]

end DerivedSplit
end ZilberPink.Coordinates.Variation
