import ZilberPink.LegendreModularOrbits
import ZilberPink.CMSheets

/-!
# Removing scalar modular orbits from a diagonal correspondence
-/

namespace ZilberPink.Legendre.CM

open Delta MatrixGroups
noncomputable section

/-- Left modular translates of scalar matrices. -/
def ScalarOrbit (A : MatZ) : Prop := ∃ k : ℤ, ∃ g : SL(2,ℤ), A = k • (g : MatZ)

theorem ScalarOrbit.mul_left {A : MatZ} (h : ScalarOrbit A) (g : SL(2,ℤ)) :
    ScalarOrbit ((g:MatZ)*A) := by
  obtain ⟨k,a,rfl⟩ := h
  exact ⟨k,g*a,by rw [mul_smul_comm,Matrix.SpecialLinearGroup.coe_mul]⟩

theorem ScalarOrbit.of_mul_left {A : MatZ} {g : SL(2,ℤ)} (h : ScalarOrbit ((g:MatZ)*A)) :
    ScalarOrbit A := by
  have he := h.mul_left g⁻¹
  rwa [← mul_assoc,← Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel,Matrix.SpecialLinearGroup.coe_one,
    one_mul] at he

private theorem det_scalar (g : SL(2,ℤ)) (k : ℤ) : (k • (g:MatZ)).det = k^2 := by
  rw [Matrix.det_smul,g.property,Fintype.card_fin,mul_one]

theorem ScalarOrbit.value {A : MatZ} (h : ScalarOrbit A) (ha : 0 < A.det) {z : ℂ} (hz : 0 < z.im) :
    J (frac A z) = J z := by
  obtain ⟨k,g,rfl⟩ := h
  rw [det_scalar] at ha
  have hk : (k:ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by intro he; simp [he] at ha)
  have ht (i : Fin 2) : row (k • (g:MatZ)) z i = k * row g z i := by
    simp only [row,Matrix.smul_apply,smul_eq_mul,Int.cast_mul,mul_add,mul_assoc]
  have he : frac (k • (g:MatZ)) z = frac g z := by
    rw [frac,ht,ht,mul_div_mul_left _ _ hk]
    rfl
  rw [he,modular_J.frac g hz]

theorem not_scalarOrbit {A : MatZ} (ha : 1 < A.det) (h : A 1 0 = 1) : ¬ ScalarOrbit A := by
  rintro ⟨k,g,rfl⟩
  rw [det_scalar] at ha
  change k*g 1 0 = 1 at h
  have hk : k = 1 ∨ k = -1 := Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr ⟨_,h.symm⟩)
  rcases hk with rfl | rfl <;> norm_num at ha

/-- A diagonal occurrence after discarding scalar orbits. -/
def Returns (N : ℕ) (z : ℂ) : Prop :=
  ∃ A : Rep N, ¬ ScalarOrbit A.mat ∧ J (frac A.mat z) = J z

theorem returns_iff {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im) :
    Returns N z ↔ ∃ A : MatZ, A.det = N ∧ ¬ ScalarOrbit A ∧ frac A z = z := by
  constructor
  · rintro ⟨A,ha,he⟩
    obtain ⟨g,hg⟩ := (J_eq_iff hz (frac_pos (A.det_pos hN) hz)).mp he.symm
    exact ⟨(g:MatZ)*A.mat,by rw [Matrix.det_mul,g.property,one_mul,A.det],
      fun h => ha h.of_mul_left,by rw [CM.frac_mul _ (A.det_pos hN) hz,hg]⟩
  rintro ⟨A,hA,h,he⟩
  obtain ⟨B,g,hg⟩ := Rep.exists_of_det hN A hA
  refine ⟨B,fun hb => h (hg.symm ▸ hb.mul_left g),?_⟩
  rw [← modular_J.frac_mul g (B.det_pos hN) hz,← hg,he]

end
end ZilberPink.Legendre.CM
