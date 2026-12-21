import ZilberPink.GradingOrbit
import ZilberPink.HiggsScalarMatrix
import ZilberPink.LieInclusion
import ZilberPink.RationalLieSpace

/-!
# Algebraicity of the Hodge grading at orbit rank zero

Every field derivative of the grading belongs to the point Lie algebra.
It is also a commutator with the grading. At rank zero the Lie algebra
centralizes the grading, so this commutator vanishes.
-/

namespace ZilberPink.Coordinates

open Matrix GradeProjection Set
noncomputable section

variable {r : ℕ} {G : Set (Mat r)}

theorem RationalGroup.field_derivative_mem_lie (hG : RationalGroup G)
    (δ : ArithmeticDerivation) {T : Mat r} (ht : T ∈ lieSpace hG) :
    δ.mat T ∈ lieSpace hG := by
  obtain ⟨n,b,_,hb,hi⟩ := hG.integral_lie_basis
  rw [←hb] at ht
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    have he : δ.mat (b i) = 0 := by
      ext j k
      obtain ⟨q,hq⟩ := hi i j k
      change δ (b i j k) = 0
      rw [←hq]
      simp
    rw [he]
    exact Submodule.zero_mem _
  | zero => rw [δ.mat_zero]; exact Submodule.zero_mem _
  | add x y hx hy ha hb' => rw [δ.mat_add]; exact Submodule.add_mem _ ha hb'
  | smul c x hx ha =>
    have he : δ.mat (c • x) = c • δ.mat x + δ c • x := by
      ext i j
      simp only [ArithmeticDerivation.mat,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,δ.leibniz]
      ring
    rw [he]
    exact Submodule.add_mem _ (Submodule.smul_mem _ c ha) (Submodule.smul_mem _ _ (hb ▸ hx))

variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

theorem field_derivative_grade (δ : ArithmeticDerivation) (hB : B.det ≠ 0) :
    δ.mat (grade w a B) = bracket (grade w a B) (-(δ.mat B * B⁻¹)) := by
  let L := diagonal (fun i => ((2*a i-w : ℤ) : ℂ))
  have he : δ.mat L = 0 := by
    ext i j
    change δ (L i j) = 0
    by_cases h : i = j
    · subst j
      simp only [L,diagonal_apply_eq]
      rw [show δ ((2*a i-w : ℤ) : ℂ) = 0 from δ.map_intCast _]
    · simp [L,h]
  change δ.mat (B * L * B⁻¹) = B * L * B⁻¹ * -(δ.mat B * B⁻¹) - -(δ.mat B * B⁻¹) * (B * L * B⁻¹)
  simp only [δ.mat_mul,δ.mat_inv hB,he,zero_mul,zero_add,mul_neg,neg_mul,mul_assoc,
    nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hB)]
  abel

namespace Polarized
variable (hB : Polarized w a Q B)
    (h₀ : Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB.basis)) = 0)

include hB h₀ in
theorem commute_grade_of_rank_zero {T : Mat r} (hT : T ∈ lie (pointGroup w a B)) :
    Commute (grade w a B) T := by
  let hG := rational_pointGroup w a B hB.basis
  have h := grading_orbit_rank hG hB (torus_le_pointGroup w a B)
  rw [h₀,mul_zero] at h
  have he := Submodule.finrank_eq_zero.mp (Int.natCast_eq_zero.mp h)
  have hm : bracket (grade w a B) T ∈ (lieSpace hG).map (bracket (grade w a B)) := ⟨T,hT,rfl⟩
  rw [he] at hm
  exact sub_eq_zero.mp hm

include hB h₀ in
theorem algebraic_grade_of_rank_zero (i j : Fin r) : IsAlgebraic ℚ (grade w a B i j) := by
  apply ArithmeticDerivation.detects
  intro δ
  have he : δ.mat (grade w a B) = 0 := by
    let hG := rational_pointGroup w a B hB.basis
    have ht := hG.field_derivative_mem_lie δ (grade_mem_lie w a B hB.basis)
    have hc : bracket (grade w a B) (δ.mat (grade w a B)) = 0 :=
      sub_eq_zero.mpr (hB.commute_grade_of_rank_zero h₀ ht).eq
    apply sandwich_inj (isUnit_iff_ne_zero.mpr hB.basis)
    ext k l
    rw [map_zero,Matrix.zero_apply]
    by_cases eq : a k = a l
    · rw [field_derivative_grade δ hB.basis,bracket_coord w a hB.basis,eq,sub_self,mul_zero,
        Int.cast_zero,zero_mul]
    have hh := bracket_coord w a hB.basis (δ.mat (grade w a B)) k l
    rw [hc,map_zero,Matrix.zero_apply] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (Int.cast_ne_zero.mpr (by omega))
  exact congrArg (fun T : Mat r => T i j) he

end Polarized
end
end ZilberPink.Coordinates
