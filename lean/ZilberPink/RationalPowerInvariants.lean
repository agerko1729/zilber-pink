import ZilberPink.AffinePowerMonodromy
import ZilberPink.PeriodMovingCover

/-!
# Trivial invariant space on powers of the moving adjoint

An invariant vector for the moving Lie algebra represents a
central element in the original monodromy Lie algebra.
Injectivity of the bracket representation rules this out.
-/

namespace ZilberPink.Coordinates

open HodgeSum
noncomputable section

namespace Variation

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n m r s : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel Y m} (V : Variation M r)

/-- The infinitesimal monodromy representation has zero invariant space. -/
def NoMonodromyInvariants (z : X) : Prop :=
  ∀ v : Vec r, (∀ T ∈ lieSpace (V.rational_algebraicMonodromy z), T.mulVec v = 0) → v = 0

theorem productSum_noMonodromyInvariants (W : Variation N s) (hw : W.weight = V.weight)
    (x : M.Product N) (hV : V.NoMonodromyInvariants x.fst) (hW : W.NoMonodromyInvariants x.snd) :
    (V.productSum W hw).NoMonodromyInvariants x := by
  intro u hu
  apply ext_vec
  · apply hW
    intro T ht
    rw [← left_mulVec T (0 : Mat r)]
    exact congrArg left (hu _ (V.block_mem_productSum_lie W hw x
      (lieSpace (V.rational_algebraicMonodromy x.fst)).zero_mem ht))
  apply hV
  intro T ht
  rw [← right_mulVec (0 : Mat s) T]
  exact congrArg right (hu _ (V.block_mem_productSum_lie W hw x ht
    (lieSpace (W.rational_algebraicMonodromy x.snd)).zero_mem))

variable [IrreducibleSpace X] {V} {hs : M.Smooth} {z : X}

theorem MonodromySplit.noMonodromyInvariants (D : V.MonodromySplit hs z) :
    D.moving.variation.NoMonodromyInvariants z := by
  intro v hv
  have hc (T : Mat r) (hT : T ∈ lieSpace (V.rational_algebraicMonodromy z)) :
      Commute (D.E.basisMap v) T := by
    have he : D.E.ad T ∈ lieSpace (D.moving.variation.rational_algebraicMonodromy z) :=
      D.map_monodromy_eq.le ⟨T,hT,rfl⟩
    have hh : D.E.basisMap ((D.E.ad T).mulVec v) = T * D.E.basisMap v - D.E.basisMap v * T :=
      IntegralEmbedding.ad_mulVec D.monodromy
        (fun _ h => (V.rational_algebraicMonodromy z).commutator_mem_lie hT h) v
    rw [hv _ he,map_zero] at hh
    exact (sub_eq_zero.mp hh.symm).symm
  have he := IntegralEmbedding.ad_eq_zero_of_commute D.monodromy hc
  apply D.bracketMatrix_injective
  rw [D.E.bracketMatrix_mulVec,D.E.bracketMatrix_mulVec,he,map_zero,map_zero]

end Variation

theorem ModelObj.joint_noMonodromyInvariants (D B : ModelObj) {w : ℤ}
    (W : WeightedVariation B.M w) {z : B.X} (h : W.V.NoMonodromyInvariants z) (k : ℕ) :
    ∃ x, (D.joint B W k).V.NoMonodromyInvariants x := by
  induction k with
  | zero => exact ⟨Classical.arbitrary D.X,fun _ _ => funext fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := ih
    rw [ModelObj.joint_succ]
    let J := D.joint B W k
    exact ⟨⟨x,z⟩,J.V.productSum_noMonodromyInvariants W.V (W.weight.trans J.weight.symm) ⟨x,z⟩ hx h⟩

end
end ZilberPink.Coordinates
