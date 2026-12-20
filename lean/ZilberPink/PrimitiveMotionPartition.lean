import ZilberPink.PrimitiveMotionIdeal
import ZilberPink.JointDominanceResidual

/-!
# Splitting the adjoint system into two positive ranks
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open EndHodge Module
namespace Variation

variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X}

structure LiePartition (V : Variation A.M r) (z : A.X) where
  s : ℕ
  t : ℕ
  E : IntegralEmbedding (r*r) s
  F : IntegralEmbedding (r*r) t
  first : (V.based A.smooth z).endomorphisms.Subsystem E
  second : (V.based A.smooth z).endomorphisms.Subsystem F
  full : E.space ⊔ F.space = V.monodromySpace z
  disjoint : Disjoint E.space F.space
  spos : 0 < s
  tpos : 0 < t

theorem exists_partition (h : ¬ V.NoProperAdjointSubspace z) : Nonempty (V.LiePartition z) := by
  unfold NoProperAdjointSubspace at h
  push Not at h
  obtain ⟨U,hr,hU,hG,h₀,hn⟩ := h
  obtain ⟨s,E,he,⟨D⟩⟩ := V.exists_invariantSubsystem z hr hU hG
  obtain ⟨M⟩ := V.exists_monodromySplit_smooth A.smooth z
  have hh : E.space ≤ M.E.space := by rw [he,M.monodromy];exact fun _ h => hU h
  obtain ⟨t,F,_,hd,hu,⟨B⟩⟩ := D.exists_complement M.moving z (fun _ => rfl) hh
  refine ⟨⟨s,t,E,F,D,B,hu.trans M.monodromy,hd,Nat.pos_of_ne_zero ?_,Nat.pos_of_ne_zero ?_⟩⟩
  · intro h
    have hz := Submodule.finrank_eq_zero.mp (E.finrank_space.trans h)
    apply h₀
    apply bot_unique
    intro X hx
    have hy : pack X ∈ E.space := by rw [he];change unpack (pack X) ∈ U;rwa [unpack_pack]
    rw [hz,Submodule.mem_bot] at hy
    rw [←unpack_pack X,hy]
    exact Submodule.zero_mem _
  intro h
  have hz := Submodule.finrank_eq_zero.mp (F.finrank_space.trans h)
  rw [hz,sup_bot_eq,he,M.monodromy] at hu
  apply hn
  refine le_antisymm hU (fun X hx => ?_)
  have hy : pack X ∈ subspace U := hu.ge ((pack_mem_lieSubspace (V.rational_algebraicMonodromy z)).mpr hx)
  change unpack (pack X) ∈ U at hy
  rwa [unpack_pack] at hy

theorem LiePartition.ranks (D : V.LiePartition z) : D.s+D.t = V.monodromyDimension z := by
  obtain ⟨M⟩ := V.exists_monodromySplit_smooth A.smooth z
  have h := Submodule.finrank_sup_add_finrank_inf_eq D.E.space D.F.space
  rw [D.full,←M.monodromy,D.disjoint.eq_bot,finrank_bot,add_zero,M.E.finrank_space,
    D.E.finrank_space,D.F.finrank_space,M.rank_eq] at h
  exact h.symm

end Variation
end
end ZilberPink.Coordinates
