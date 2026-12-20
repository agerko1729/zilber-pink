import ZilberPink.MixedWordsAdapted
import ZilberPink.FrickeIdealSimple
import ZilberPink.FrickeIdealDichotomy

/-!
# The two orthogonal simple ideals of a rank-six moving Lie algebra
-/

namespace ZilberPink.Fuchsian.MixedWords

open Coordinates Matrix Module Set LieAlgebra LieAlgebra.IsKilling
noncomputable section

theorem simple_three (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsSimple ℂ L]
    (h : finrank ℂ L ≤ 7) (hp : 0 < finrank ℂ L) : finrank ℂ L = 3 := by
  have hd := FrickeIdeal.simple_dimension L h
  obtain ⟨x,hx⟩ := exists_isCartanSubalgebra_engel ℂ L
  let H := LieSubalgebra.engel ℂ x
  letI : H.IsCartanSubalgebra := hx
  obtain ⟨t,ht,hk,hu⟩ := FrickeCartan.root_count (rootSystem H)
  rw [Subspace.dual_finrank_eq] at hk hu
  have he := FrickeCartan.dimension_eq_roots H
  rw [← Fintype.card_coe] at he
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card H.root by omega)
  have hh := FrickeIdeal.rank_one (rootSystem H) j (by omega)
  rw [Subspace.dual_finrank_eq] at hh
  omega

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {m r : ℕ} {M : ProjectiveModel X m}
  {V : Variation M r} {hs : M.Smooth} {x : X} (D : V.MonodromySplit hs x)

theorem bracket_frames (hr : D.s = 6) : Nonempty (Frames D.E.bracketGroup) := by
  letI := D.isSemisimple_movingLie ℂ
  let L := D.movingLie ℂ
  let f := D.movingLieEquiv ℂ
  have hd : finrank ℂ L = 6 := by rw [← f.finrank_eq,finrank_pi,Fintype.card_fin,hr]
  obtain ⟨n,I,hI,hspan,_⟩ := FrickeIdeal.ideal_decomposition D
  have hp : 0 < n := by
    by_contra! hn
    have hk : n = 0 := by omega
    subst n
    rw [iSup_of_empty] at hspan
    have he := congrArg (fun S : Submodule ℂ (Vec D.s) => finrank ℂ S) hspan
    dsimp only at he
    rw [finrank_bot,finrank_top,finrank_pi,Fintype.card_fin,hr] at he
    omega
  let J := I ⟨0,hp⟩
  have hj : IsAtom J := hI _
  letI := LieAlgebra.IsSemisimple.isSimple_of_isAtom J hj
  let U := J.toSubmodule
  let W := J.killingCompl.toSubmodule
  have hu : finrank ℂ U = 3 := by
    apply simple_three J
    · exact U.finrank_le.trans (hd.le.trans (by decide))
    have hn : U ≠ ⊥ := fun h => hj.ne_bot (LieSubmodule.toSubmodule_injective h)
    exact Nat.pos_of_ne_zero (fun h => hn (Submodule.finrank_eq_zero.mp h))
  have hc : IsCompl U W := LieSubmodule.isCompl_toSubmodule.mpr J.isCompl_killingCompl
  have hw : finrank ℂ W = 3 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hc.sup_eq_top,hc.inf_eq_bot,finrank_top,finrank_bot,hd,hu] at h
    omega
  have hm (J : LieIdeal ℂ L) : D.idealCoordinates J = J.toSubmodule.map f.symm.toLinearMap :=
    Submodule.comap_equiv_eq_map_symm _ _
  have ht : D.idealCoordinates J ⊔ D.idealCoordinates J.killingCompl = ⊤ := by
    rw [hm,hm,← Submodule.map_sup,hc.sup_eq_top,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr f.symm.surjective
  have hi (J : LieIdeal ℂ L) : finrank ℂ (D.idealCoordinates J) = finrank ℂ J.toSubmodule := by
    rw [hm]
    exact f.symm.finrank_map_eq _
  have hK : (D.E.killing ℂ).IsSymm :=
    ⟨fun v w => Matrix.trace_mul_comm (D.E.adjointMap ℂ v) (D.E.adjointMap ℂ w)⟩
  refine exists_frames hK (D.nondegenerate_killing ℂ)
    (fun T hT => GroupRigidity.killing_invariant D hT) ht ?_ ((hi J).trans hu)
    ((hi J.killingCompl).trans hw) (fun T hT => FrickeIdeal.atom_dichotomy D J hj hT)
  intro v hv w hw
  rw [D.killing_eq]
  exact J.mem_killingCompl.mp hw _ hv

end
end ZilberPink.Fuchsian.MixedWords
