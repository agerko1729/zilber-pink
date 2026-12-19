import ZilberPink.MOCentral
import ZilberPink.EASplit

/-!
# Splitting off the monodromy Lie algebra

Inside the adjoint variation take the monodromy Lie algebra
and its polarization-orthogonal complement. The two lattices
span the adjoint space over ℂ. Neither a level change nor
equality of the integral direct sum with the full lattice
is required.
-/

namespace ZilberPink.Coordinates.Variation

open Set EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (z : X)

structure MonodromySplit where
  s : ℕ
  t : ℕ
  E : IntegralEmbedding (r * r) s
  F : IntegralEmbedding (r * r) t
  moving : (V.based hs z).endomorphisms.Subsystem E
  fixed : (V.based hs z).endomorphisms.Subsystem F
  disjoint : Disjoint E.space F.space
  monodromy : E.space = V.monodromySpace z
  full : E.space ⊔ F.space = lieSubspace (V.rational_genericGroup hs z)
  zero : fixed.variation.data.p (whole X) = 0

theorem exists_monodromySplit (h : M.FixedPart) : Nonempty (V.MonodromySplit hs z) := by
  obtain ⟨s, E, he, ⟨D⟩⟩ := V.exists_monodromySubsystem hs z (V.normalMonodromy_of_fixedPart z h)
  obtain ⟨u, K, hk, ⟨B⟩⟩ := V.exists_adjointSubsystem hs z
  have hh : E.space ≤ K.space := he.le.trans ((V.monodromySpace_le hs z).trans hk.ge)
  obtain ⟨t, F, _, hd, hu, ⟨C⟩⟩ := D.exists_complement B z (fun _ => rfl) hh
  have hf := hu.trans hk
  exact ⟨⟨s, t, E, F, D, C, hd, he, hf, C.period_zero_of_disjoint h (le_sup_right.trans hf.le) (he ▸ hd)⟩⟩

theorem exists_monodromySplit_compact (hk : M.ClassicallyCompact) : Nonempty (V.MonodromySplit hs z) :=
  V.exists_monodromySplit hs z (M.fixedPart_compact hs hk)

namespace MonodromySplit

variable {V hs z} (D : V.MonodromySplit hs z)

theorem commute {A T : Mat r} (ha : A ∈ lie (V.algebraicMonodromy z)) (ht : pack T ∈ D.F.space) :
    Commute A T :=
  D.fixed.commute_of_period_zero (subspace_matrixSpace D.F.space).symm D.zero _ ha _ ht

include D in
theorem actions_eq (A : Mat r) (ha : A ∈ lie (V.genericGroup z)) :
    ∃ B ∈ lie (V.algebraicMonodromy z), ∀ T ∈ lie (V.algebraicMonodromy z), Commute (A - B) T := by
  have hm : pack A ∈ D.E.space ⊔ D.F.space := by
    rw [D.full, pack_mem_lieSubspace]
    exact ha
  obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp hm
  rw [D.monodromy] at hu
  refine ⟨unpack u, hu, fun T ht => ?_⟩
  have hd : A - unpack u = unpack v := by
    apply sub_eq_iff_eq_add'.mpr
    exact (unpack_pack A).symm.trans (congrArg unpack he.symm)
  rw [hd]
  exact (D.commute ht (by rwa [pack_unpack])).symm

theorem captures : (V.based hs z).CapturesBrackets (D.E.space ⊔ D.F.space) := by
  apply V.capturesBrackets_of_derived hs z
  rw [D.full]
  exact fun _ hv => (V.rational_genericGroup hs z).derivedSpan_le hv

noncomputable def joint : WeightedVariation M 0 := D.moving.weighted.plus D.fixed.weighted

theorem orbit (Z : Subvariety X) : D.joint.V.data.a Z = V.data.a Z := by
  have hc := D.captures
  exact ((V.based hs z).orbit_subsystems D.moving D.fixed D.disjoint hc Z).trans
    (congrArg (fun d => d.a Z) (V.based_data hs z))

theorem special : D.joint.V.data.special = V.data.special :=
  D.joint.V.special_eq_of_orbit_shift hs (c := 0) fun Z => (D.orbit Z).trans (add_zero _).symm

theorem defect : D.joint.V.data.e = V.data.e := funext fun Z => congrArg (· - sdim Z) (D.orbit Z)

theorem finiteOptima_iff : D.joint.V.FiniteOptima ↔ V.FiniteOptima := by
  unfold FiniteOptima
  rw [D.defect]

end MonodromySplit
end ZilberPink.Coordinates.Variation
