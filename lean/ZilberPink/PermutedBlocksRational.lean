import ZilberPink.PermutedBlocksRank

/-!
# Rationality of an ideal and its Killing complement
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

def Defined (U : Submodule ℂ (Vec r)) : Prop :=
  ∀ (σ : ℂ ≃+* ℂ) v, v ∈ U → σ ∘ v ∈ U

theorem killing_aut (σ : ℂ ≃+* ℂ) (u v : Vec D.s) :
    D.E.killing ℂ (σ ∘ u) (σ ∘ v) = σ (D.E.killing ℂ u v) := by
  have he (w : Vec D.s) : D.E.adjointMap ℂ (σ ∘ w) = (D.E.adjointMap ℂ w).map σ := by
    let T := D.E.structureMatrix.map (Int.castRingHom ℂ)
    have ht : T.map σ.toRingHom = T := by ext; simp [T]
    have hm : T.mulVec (σ ∘ w) = σ ∘ T.mulVec w := by
      funext k
      change _ = σ.toRingHom (T.mulVec w k)
      rw [σ.toRingHom.map_mulVec,ht]
      rfl
    change EndHodge.unpack (T.mulVec (σ ∘ w)) = _
    rw [hm]
    rfl
  rw [IntegralEmbedding.killing_apply,IntegralEmbedding.killing_apply,he,he,←Matrix.map_mul]
  simp only [Matrix.trace,diag_apply,map_apply,map_sum]

theorem compl_defined (hj : Defined (D.idealCoordinates J)) :
    Defined (D.idealCoordinates J.killingCompl) := by
  intro σ v hv
  apply J.mem_killingCompl.mpr
  intro w hw
  obtain ⟨u,rfl⟩ := (D.movingLieEquiv ℂ).surjective w
  have hu := hj σ.symm u hw
  have he : σ ∘ (σ.symm ∘ u) = u := funext fun k => σ.apply_symm_apply _
  change killingForm ℂ (D.movingLie ℂ) (D.movingLieEquiv ℂ u) (D.movingLieEquiv ℂ (σ ∘ v)) = 0
  rw [← D.killing_eq,←he,killing_aut,D.killing_eq]
  exact (congrArg σ (J.mem_killingCompl.mp hv _ hu)).trans (map_zero σ)

theorem double_compl (hs : D.s = 6) (hJ : IsAtom J) :
    J.killingCompl.killingCompl = J := by
  symm
  apply LieSubmodule.toSubmodule_injective
  apply Submodule.eq_of_le_of_finrank_eq
  · intro u hu
    apply J.killingCompl.mem_killingCompl.mpr
    intro v hv
    haveI := D.isKilling_movingLie ℂ
    exact FrickeIdeal.killing_disjoint J.isCompl_killingCompl.disjoint.symm hv hu
  change finrank ℂ J = finrank ℂ J.killingCompl.killingCompl
  rw [← coordinates_dim D J,← coordinates_dim D J.killingCompl.killingCompl,
    atom_three D J (by omega) hJ,compl_dim D J.killingCompl hs (compl_atom D J hs hJ)]

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
