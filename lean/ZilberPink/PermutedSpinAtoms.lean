import ZilberPink.PermutedBlocksIdentify

/-! Bracket automorphisms permute the simple ideals in any rank. -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine
variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r} {z : Space P}
variable (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

theorem atom_transition (N : LieIdeal ℂ (D.movingLie ℂ)) (hj : IsAtom J) {T : Mat D.s} (ht : T ∈ D.E.bracketGroup) :
    MapsTo T.mulVec (D.idealCoordinates J) (D.idealCoordinates N) ∨
    MapsTo T.mulVec (D.idealCoordinates J) (D.idealCoordinates N.killingCompl) := by
  let e := D.movingLieEquiv ℂ
  let f := e.toLinearMap.comp (T.mulVecLin.comp e.symm.toLinearMap)
  have he (u) : f (e u) = e (T.mulVec u) := by
    change e (T.mulVec (e.symm (e u))) = _
    rw [e.symm_apply_apply]
  have hf (v w) : f ⁅v,w⁆ = ⁅f v,f w⁆ := by
    obtain ⟨v,rfl⟩ := e.surjective v
    obtain ⟨w,rfl⟩ := e.surjective w
    have hb (a b) : ⁅e a,e b⁆ = e (D.E.br ℂ a b) := (D.movingLieEquiv_br ℂ a b).symm
    rw [hb,he,he,he,hb,ht.2]
  let F : D.movingLie ℂ →ₗ⁅ℂ⁆ D.movingLie ℂ := { toLinearMap := f, map_lie' := hf _ _ }
  let K := N.comap F
  have hk (v) : e v ∈ K ↔ e (T.mulVec v) ∈ N := by
    change f (e v) ∈ N ↔ _
    rw [he]
  by_cases hu : J ≤ K
  · exact .inl (fun v hv => (hk v).mp (hu hv))
  right
  have hd := hj.not_le_iff_disjoint.mp hu
  intro v hv
  apply N.mem_killingCompl.mpr
  intro y hy
  obtain ⟨w,rfl⟩ := e.surjective y
  obtain ⟨w,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht.1)) w
  have hh := FrickeIdeal.killing_disjoint hd.symm ((hk w).mpr hy) (show e v ∈ J from hv)
  exact (D.killing_eq ℂ _ _).symm.trans ((GroupRigidity.killing_invariant D ht w v).trans
    ((D.killing_eq ℂ w v).trans hh))

theorem exists_source_atom {n : ℕ} (K : Fin n → LieIdeal ℂ (D.movingLie ℂ)) (hk : ∀ j, IsAtom (K j))
    (ha : ⨆ j, D.idealCoordinates (K j) = ⊤) {T : Mat D.s} (ht : T ∈ D.E.bracketGroup) (hJ : IsAtom J) :
    ∃ j, MapsTo T.mulVec (D.idealCoordinates (K j)) (D.idealCoordinates J) := by
  by_contra! hn
  have he : (⊤ : Submodule ℂ (Vec D.s)) ≤ (D.idealCoordinates J.killingCompl).comap T.mulVecLin := by
    rw [←ha]
    exact iSup_le fun j => (atom_transition D (K j) J (hk j) ht).resolve_left (hn j)
  have hu : D.idealCoordinates J.killingCompl = ⊤ := by
    have hs : Surjective T.mulVecLin := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht.1))
    rw [←Submodule.map_le_iff_le_comap,Submodule.map_top,LinearMap.range_eq_top.mpr hs] at he
    exact top_unique he
  have hb := (coordinates_compl D J).inf_eq_bot
  rw [hu, inf_top_eq] at hb
  apply hJ.ne_bot
  refine bot_unique fun u hu => ?_
  obtain ⟨v,rfl⟩ := (D.movingLieEquiv ℂ).surjective u
  have hv : v ∈ D.idealCoordinates J := hu
  rw [hb,Submodule.mem_bot] at hv
  rw [hv,map_zero]
  exact LieSubmodule.zero_mem _

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
