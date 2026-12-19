import ZilberPink.GramVolumeSum

namespace ZilberPink.GramVolume

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix GramLeak
open scoped ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I]

theorem gram_pos (X : Frame I) : (gram X).PosDef := by
  have h : IsUnit X.valᴴ := X.isUnit.star
  simpa only [conjTranspose_conjTranspose,gram] using
    (PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.mpr h))

private theorem exists_frame {A : Matrix I I ℂ} (h : A.PosDef) : ∃ X : Frame I, gram X = A := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg
  rw [star_eq_conjTranspose] at hB
  have he : IsUnit Bᴴ := by
    apply (isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    intro hn
    exact (unit_det h).ne_zero (by rw [hB,det_mul,hn,zero_mul])
  refine ⟨he.unit,?_⟩
  simp only [gram,IsUnit.unit_spec,conjTranspose_conjTranspose,hB]

variable {G : Type} [Group G] [Fintype G] (ρ : G →* Equiv.Perm I)
    (X : Frame I)

def translate (g : G) := (ρ g)⁻¹.permMatrix ℂ * gram X * ((ρ g)⁻¹.permMatrix ℂ)ᴴ

/-- Summing the orbit of the covariance gives a parallel anchor
dominating the original covariance. -/
theorem exists_anchor : ∃ Z : Frame I, Parallel ρ Z ∧ gram X ≤ gram Z ∧ gram Z = ∑ g, translate ρ X g := by
  let T := (Matrix.permMatrixHom (R := ℂ)).comp ρ
  let A := ∑ g, translate ρ X g
  have he (g : G) : translate ρ X g = T g * gram X * (T g)ᴴ := rfl
  have h₁ : translate ρ X 1 = gram X := by simp [he]
  have hle : gram X ≤ A := by
    rw [← h₁]
    exact Finset.single_le_sum (fun g _ => ((gram_pos X).posSemidef.mul_mul_conjTranspose_same (T g)).nonneg)
      (Finset.mem_univ 1)
  have hpos : A.PosDef := by
    have h := (gram_pos X).add_posSemidef (Matrix.le_iff.mp hle)
    rwa [add_sub_cancel] at h
  obtain ⟨Z,hZ⟩ := exists_frame hpos
  refine ⟨Z,fun g => ?_,hZ.symm ▸ hle,hZ⟩
  have hc : T g * A * (T g)ᴴ = A := by
    unfold A
    rw [Finset.mul_sum,Finset.sum_mul]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans (Equiv.sum_comp (Equiv.mulLeft g) (translate ρ X))
    change _ = translate ρ X (g*a)
    simp only [he,map_mul,conjTranspose_mul,mul_assoc]
  have hu : (T g)ᴴ*T g = 1 := by
    change ((ρ g)⁻¹.permMatrix ℂ)ᴴ * (ρ g)⁻¹.permMatrix ℂ = 1
    simp [← permMatrix_mul]
  change T g*gram Z = gram Z*T g
  rw [hZ]
  exact (by rw [mul_assoc,hu,mul_one] : T g*A = T g*A*(T g)ᴴ*T g) |>.trans (congrArg (· * T g) hc)

end
end ZilberPink.GramVolume
