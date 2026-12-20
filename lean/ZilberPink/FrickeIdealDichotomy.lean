import ZilberPink.FrickeIdealLie
import ZilberPink.GroupRigidityKilling

/-!
# A bracket automorphism either preserves a simple ideal or moves it orthogonally
-/

namespace ZilberPink.Fuchsian.FrickeIdeal

open Coordinates Matrix Module Set
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {m r : ℕ} {M : ProjectiveModel X m}
  {V : Variation M r} {hs : M.Smooth} {x : X} (D : V.MonodromySplit hs x)
  (J : LieIdeal ℂ (D.movingLie ℂ))

theorem atom_dichotomy (hj : IsAtom J) {T : Mat D.s} (ht : T ∈ D.E.bracketGroup) :
    MapsTo T.mulVec (D.idealCoordinates J) (D.idealCoordinates J) ∨
    MapsTo T.mulVec (D.idealCoordinates J) (D.idealCoordinates J.killingCompl) := by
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
  let K := J.comap F
  have hk (v) : e v ∈ K ↔ e (T.mulVec v) ∈ J := by
    change f (e v) ∈ J ↔ _
    rw [he]
  by_cases hu : J ≤ K
  · exact .inl (fun v hv => (hk v).mp (hu hv))
  right
  have hd := hj.not_le_iff_disjoint.mp hu
  intro v hv
  apply J.mem_killingCompl.mpr
  intro y hy
  obtain ⟨w,rfl⟩ := e.surjective y
  obtain ⟨w,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht.1)) w
  have hh := killing_disjoint hd.symm ((hk w).mpr hy) (show e v ∈ J from hv)
  exact (D.killing_eq ℂ _ _).symm.trans ((GroupRigidity.killing_invariant D ht w v).trans
    ((D.killing_eq ℂ w v).trans hh))

theorem atom_exclusive (hj : IsAtom J) {T : Mat D.s} (ht : T.det ≠ 0)
    (h : MapsTo T.mulVec (D.idealCoordinates J) (D.idealCoordinates J))
    (h' : MapsTo T.mulVec (D.idealCoordinates J) (D.idealCoordinates J.killingCompl)) : False := by
  letI := D.isKilling_movingLie ℂ
  apply hj.ne_bot
  refine bot_unique fun y hy => ?_
  obtain ⟨v,rfl⟩ := (D.movingLieEquiv ℂ).surjective y
  have hv : v ∈ D.idealCoordinates J := hy
  have hh : D.movingLieEquiv ℂ (T.mulVec v) ∈ J ⊓ J.killingCompl := ⟨h hv,h' hv⟩
  rw [J.isCompl_killingCompl.inf_eq_bot,LieSubmodule.mem_bot] at hh
  have hu : T.mulVec v = 0 := (D.movingLieEquiv ℂ).injective (hh.trans (map_zero _).symm)
  have hz := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht)) (hu.trans (T.mulVec_zero).symm)
  simp [hz]

end
end ZilberPink.Fuchsian.FrickeIdeal
