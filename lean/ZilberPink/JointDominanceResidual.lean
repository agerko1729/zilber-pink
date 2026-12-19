import ZilberPink.JointDominanceMinimal
import ZilberPink.JointDominanceRestriction

/-!
# Reducing realization to the remaining monodromy Lie ideal

In any reference marking there is a saturated polarized
adjoint subsystem corresponding to the smallest kernel Lie
ideal among stable maps with Hodge lifts. Realization of the
original system is equivalent to realization of this one
full-moving weight-zero system.
-/

namespace ZilberPink.Coordinates.Variation

open EndHodge Set Module
noncomputable section

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r) (z : A.X)

structure ResidualMonodromy where
  B : ModelObj
  f : A.X → B.X
  regular : A.M.RegularInCharts B.M f
  stable : B.M.StableOverAlgebraics
  lifts : regular.HasHodgeLifts
  minimal : ∀ (C : ModelObj) (g : A.X → C.X) (hg : A.M.RegularInCharts C.M g), C.M.StableOverAlgebraics →
    hg.HasHodgeLifts → V.kernelLie z regular ≤ V.kernelLie z hg
  s : ℕ
  t : ℕ
  E : IntegralEmbedding (r*r) s
  F : IntegralEmbedding (r*r) t
  residual : (V.based A.smooth z).endomorphisms.Subsystem E
  complement : (V.based A.smooth z).endomorphisms.Subsystem F
  space : E.space = subspace (V.kernelLie z regular)
  full : E.space ⊔ F.space = V.monodromySpace z
  disjoint : Disjoint E.space F.space

theorem exists_residualMonodromy : Nonempty (V.ResidualMonodromy z) := by
  obtain ⟨B,f,hf,hb,hl,hm⟩ := V.exists_minimal_kernelLie z
  obtain ⟨s,E,he,⟨D⟩⟩ := V.exists_subgroupSubsystem z (hf.loops z).ker
  obtain ⟨M⟩ := V.exists_monodromySplit_smooth A.smooth z
  have hh : E.space ≤ M.E.space := by rw [he,M.monodromy]; exact fun _ h => V.subgroupLie_le z _ h
  obtain ⟨t,F,_,hd,hu,⟨P⟩⟩ := D.exists_complement M.moving z (fun _ => rfl) hh
  exact ⟨⟨B,f,hf,hb,hl,hm,s,t,E,F,D,P,he,hu.trans M.monodromy,hd⟩⟩

namespace ResidualMonodromy

variable {V z} (D : V.ResidualMonodromy z)

theorem space_unique (P : V.ResidualMonodromy z) : D.E.space = P.E.space := by
  have he := le_antisymm (D.minimal P.B P.f P.regular P.stable P.lifts)
    (P.minimal D.B D.f D.regular D.stable D.lifts)
  rw [D.space,P.space,he]

theorem fullLie : D.residual.variation.FullMonodromyLie A.smooth z :=
  D.residual.fullLie_of_monodromy_le (le_sup_left.trans D.full.le)

theorem rank_eq : D.residual.variation.monodromyDimension z = D.s :=
  D.residual.monodromyDimension_of_split D.complement D.full D.disjoint

theorem rank_le : D.s ≤ V.monodromyDimension z := by
  obtain ⟨M⟩ := V.exists_monodromySplit_smooth A.smooth z
  rw [← M.rank_eq,← M.E.finrank_space,← D.E.finrank_space]
  exact Submodule.finrank_mono (le_sup_left.trans (D.full.le.trans M.monodromy.ge))

theorem unseen : D.residual.variation.UnseenByTargets z := by
  intro C g hg hc hl
  refine D.residual.subgroupLie_full_of_split D.complement D.full D.disjoint _ fun X hx => ?_
  apply D.minimal C g hg hc hl
  change pack X ∈ D.E.space at hx
  rwa [D.space,mem_subspace,unpack_pack] at hx

theorem positive_period (hs : 0 < D.s) : 0 < D.residual.variation.data.p (whole A.X) := by
  have hp : 0 ≤ D.residual.variation.data.p (whole A.X) := Int.natCast_nonneg _
  by_contra! hn
  have hz := D.residual.variation.monodromyDimension_zero_of_period_zero z (le_antisymm hn hp)
  rw [D.rank_eq] at hz
  omega

theorem complement_finite : D.complement.variation.FiniteKernelImage D.regular z := by
  refine D.complement.finiteOn_of_centralizes fun X hX Y hY =>
    D.residual.commutes_of_split D.complement D.full D.disjoint ?_ hY
  change pack X ∈ D.E.space
  rw [D.space,mem_subspace,unpack_pack]
  exact hX

theorem complement_inclusion : ∃ W : WeightedVariation D.B.M 0,
    (W.V.pullback D.regular).LoopInclusion D.complement.variation z := by
  obtain ⟨E⟩ := D.complement.variation.exists_monodromySplit_smooth A.smooth z
  obtain ⟨W,hw⟩ := D.lifts E D.complement_finite
  exact ⟨W,hw.trans (D.complement.loopInclusion_of_split D.residual ((sup_comm _ _).trans D.full) D.disjoint.symm E)⟩

theorem realization_iff : Nonempty (V.MovingLoopRealization A.smooth) ↔
    Nonempty (D.residual.variation.MovingLoopRealization A.smooth) := by
  refine ⟨fun ⟨R⟩ => D.residual.realization_restrict D.complement D.full D.disjoint R,fun ⟨R⟩ => ?_⟩
  obtain ⟨W,hw⟩ := D.complement_inclusion
  exact D.residual.realization_of_split D.complement D.full D.disjoint R D.regular D.stable W hw

include D in
theorem realization_of_zero (h : D.s = 0) : Nonempty (V.MovingLoopRealization A.smooth) := by
  have hz : D.E.space = ⊥ := Submodule.finrank_eq_zero.mp (D.E.finrank_space.trans h)
  have he : V.kernelLie z D.regular = ⊥ := by
    refine bot_unique fun X hx => ?_
    have ht : pack X ∈ D.E.space := by rw [D.space,mem_subspace,unpack_pack]; exact hx
    have hh : pack X = 0 := hz.le ht
    change X = 0
    rw [← unpack_pack X,hh]
    rfl
  have hl : D.regular.HasHodgeLifts := D.lifts
  obtain ⟨R,_⟩ := hl.exists_realization D.stable ((V.finiteKernelImage_iff_kernelLie z D.regular).mpr he)
  exact ⟨R⟩

end ResidualMonodromy

theorem realization_of_unseen (h : ∀ (s : ℕ) (W : WeightedVariation A.M 0), W.r = s →
    0 < s → s ≤ V.monodromyDimension z → 0 < W.V.data.p (whole A.X) →
    W.V.FullMonodromyLie A.smooth z → W.V.monodromyDimension z = s → W.V.UnseenByTargets z →
    Nonempty (W.V.MovingLoopRealization A.smooth)) : Nonempty (V.MovingLoopRealization A.smooth) := by
  obtain ⟨D⟩ := V.exists_residualMonodromy z
  by_cases he : D.s = 0
  · exact D.realization_of_zero he
  have hs := Nat.pos_of_ne_zero he
  exact D.realization_iff.mpr (h D.s D.residual.weighted rfl hs D.rank_le (D.positive_period hs) D.fullLie D.rank_eq D.unseen)

end
end ZilberPink.Coordinates.Variation
