import ZilberPink.PermutedBlocksSign
import ZilberPink.TransportAdjointCentroid

/-!
# Centroid operators commute and preserve every Lie ideal
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

def Centroid (A : Mat D.s) : Prop := ∀ u, Commute A (D.E.adjointMap ℂ u)

variable {D J} {A T : Mat D.s}

theorem Centroid.commute (hA : Centroid D A) (hT : Centroid D T) : Commute A T := by
  let f := D.E.adjointMap ℂ
  have ha (v) : f (A.mulVec v) = A * f v :=
    Arithmetic.centralizer_adjoint _ D.adjoint_antisymmetric hA _
  have ht (v) : f (T.mulVec v) = T * f v :=
    Arithmetic.centralizer_adjoint _ D.adjoint_antisymmetric hT _
  change A * T = T * A
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  rw [←mulVec_mulVec,←mulVec_mulVec]
  apply D.adjointMap_injective ℂ
  change f (A.mulVec (T.mulVec v)) = f (T.mulVec (A.mulVec v))
  calc
    _ = A * f (T.mulVec v) := ha _
    _ = f (T.mulVec v) * A := (hA _).eq
    _ = T * (f v * A) := by rw [ht,mul_assoc]
    _ = T * (A * f v) := congrArg (T * ·) (hA v).eq.symm
    _ = _ := by rw [←ha,←ht]

theorem Centroid.preserves (hA : Centroid D A) (K : LieIdeal ℂ (D.movingLie ℂ)) :
    MapsTo A.mulVec (D.idealCoordinates K) (D.idealCoordinates K) := by
  obtain ⟨T,hT⟩ := exists_signs D K
  intro v hv
  apply (hT.plus_iff _).mp
  rw [mulVec_mulVec,←(hA.commute hT.commute_bracket).eq,←mulVec_mulVec,hT.1 _ hv]

theorem atom_nonzero (hJ : IsAtom J) : ∃ v ∈ D.idealCoordinates J, v ≠ 0 := by
  by_contra! h
  apply hJ.ne_bot
  refine bot_unique fun y hy => ?_
  obtain ⟨u,rfl⟩ := (D.movingLieEquiv ℂ).surjective y
  simp only [h u hy,map_zero,LieSubmodule.mem_bot]

theorem Centroid.scalar_on_atom (hA : Centroid D A) (hJ : IsAtom J) :
    ∃ c : ℂ, ∀ u ∈ D.idealCoordinates J, A.mulVec u = c • u := by
  let U := D.idealCoordinates J
  let f := D.movingLieEquiv ℂ
  let L : Module.End ℂ (Vec D.s) := A.mulVecLin
  obtain ⟨v,hv,hv'⟩ := atom_nonzero hJ
  haveI : Nontrivial U := ⟨⟨⟨v,hv⟩,0,fun e => hv' (congrArg Subtype.val e)⟩⟩
  let F : Module.End ℂ U := L.restrict (hA.preserves J)
  obtain ⟨c,hc⟩ := F.exists_eigenvalue
  obtain ⟨w,hw⟩ := hc.exists_hasEigenvector
  let S := (L.eigenspace c).comap f.symm.toLinearMap
  have hm (x) : f x ∈ S ↔ A.mulVec x = c • x := by
    change f.symm (f x) ∈ L.eigenspace c ↔ _
    rw [f.symm_apply_apply,Module.End.mem_eigenspace_iff]
    rfl
  have hb (x y : D.movingLie ℂ) (hy : y ∈ S) : ⁅x,y⁆ ∈ S := by
    obtain ⟨u,rfl⟩ := f.surjective x
    obtain ⟨t,rfl⟩ := f.surjective y
    rw [←D.movingLieEquiv_br,hm,←D.E.adjoint_mulVec,mulVec_mulVec,(hA u).eq,
      ←mulVec_mulVec,(hm _).mp hy,mulVec_smul]
  let K : LieIdeal ℂ (D.movingLie ℂ) := { toSubmodule := S, lie_mem := hb _ _ }
  have hk : J ≤ K := by
    by_contra hn
    have he : f w.val ∈ J ⊓ K := ⟨w.property,(hm _).mpr (congrArg Subtype.val hw.apply_eq_smul)⟩
    rw [(hJ.not_le_iff_disjoint.mp hn).eq_bot,LieSubmodule.mem_bot] at he
    exact hw.2 (Subtype.ext (f.injective (he.trans (map_zero f).symm)))
  exact ⟨c,fun x hx => (hm _).mp (hk hx)⟩

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
