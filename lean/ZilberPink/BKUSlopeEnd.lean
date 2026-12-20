import ZilberPink.AlgebraicSlopeObstruction
import ZilberPink.MXSlots

/-!
# A constant weight-zero system with algebraic splitting and positive orbit rank
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

namespace AlgebraicSlope

theorem splitting_algebraic (i j : Fin 2) : IsAlgebraic ℚ (B i j) := by
  have hI : IsAlgebraic ℚ Complex.I := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Complex.I_sq]
    exact isAlgebraic_one.neg
  have hs : star τ = τ - Complex.I - Complex.I := by
    simp [τ,sub_eq_add_neg]
  have hc : IsAlgebraic ℚ (star τ) := hs.symm ▸ (algebraic.sub hI).sub hI
  fin_cases i <;> fin_cases j
  · exact isAlgebraic_one
  · exact isAlgebraic_one
  · exact algebraic
  · exact hc

theorem end_algebraic (i j : Fin (2*2)) : IsAlgebraic ℚ (EndHodge.action B i j) := by
  let K := algebraicClosure ℚ ℂ
  let A : Matrix (Fin 2) (Fin 2) K := fun k l => ⟨_,mem_algebraicClosure_iff.mpr (splitting_algebraic k l)⟩
  have he : A.map (algebraMap K ℂ) = B := rfl
  have hA : A.det ≠ 0 := by
    intro h
    apply polarized.basis
    rw [← he]
    change ((algebraMap K ℂ).mapMatrix A).det = 0
    rw [← RingHom.map_det,h,map_zero]
  have hi (k l : Fin 2) : IsAlgebraic ℚ (B⁻¹ k l) := by
    rw [← he,← EndHodge.map_inv (algebraMap K ℂ) hA]
    exact mem_algebraicClosure_iff.mp (A⁻¹ k l).property
  exact (splitting_algebraic _ _).mul (hi _ _)

/-- Apply End to the polarized structure of slope `√2 + i`. -/
def fixedEnd (M : ProjectiveModel X n) : WeightedVariation M 0 :=
  ⟨_,(variation M).endomorphisms,rfl⟩

theorem fixedEnd_rank (M : ProjectiveModel X n) (x : X) : 0 < (fixedEnd M).V.pointOrbitRank x := by
  change 0 < (variation M).endomorphisms.pointOrbitRank x
  rw [Variation.endomorphisms_pointOrbitRank]
  let F := parabolicSpace a B
  let L := (variation M).pointLieSpace x
  change 0 < Filtered.rank F L
  have h : ¬ L ≤ F := by
    intro hl
    obtain ⟨A,hA,hn⟩ := exists_move
    have hh : A ∈ parabolic a B := hl hA
    have hm := (step_one _).mp (hh 1 _ (column_mem_step a B 0))
    apply hn
    simpa [B,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using hm
  have hl : L ⊓ F < L := lt_of_le_of_ne inf_le_left (fun he => h (inf_eq_left.mp he))
  have hd := Submodule.finrank_lt_finrank_of_lt hl
  unfold Filtered.rank
  omega

end AlgebraicSlope

end
end ZilberPink.Coordinates
