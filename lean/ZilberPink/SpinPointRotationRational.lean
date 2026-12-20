import ZilberPink.SpinPointRotationGrade
import ZilberPink.ComplexRational

/-! At a ternary point of orbit rank zero the grading spans a rational line. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Rotation

variable {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {B : Mat 3}
local notation "ι" => algebraMap ℚ ℂ

theorem grade_skew (hB : Polarized 0 a Q B) :
    (grade 0 a B).transpose * Q.map ι = -(Q.map ι * grade 0 a B) := by
  apply smul_right_injective _ Complex.I_ne_zero
  simpa only [generator,Complex.ofReal_one,one_mul,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_neg]
    using generator_skew hB 1

theorem conjugate_grade_multiple (hB : Polarized 0 a Q B) (hs : Shape a)
    (hr : Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup 0 a B hB.basis)) = 0)
    (σ : ℂ ≃+* ℂ) : ∃ t : ℂ, (grade 0 a B).map σ = t • grade 0 a B := by
  let G := rational_pointGroup 0 a B hB.basis
  let X := grade 0 a B
  have hd := grading_orbit_rank G hB (torus_le_pointGroup 0 a B)
  rw [hr,mul_zero] at hd
  have hz : (lieSpace G).map (GradeProjection.bracket X) = ⊥ :=
    Submodule.finrank_eq_zero.mp (Int.natCast_eq_zero.mp hd)
  have hh : GradeProjection.bracket X (X.map σ) = 0 := by
    rw [← Submodule.mem_bot ℂ,←hz]
    exact ⟨_,G.map_mem_lie σ (grade_mem_lie 0 a B hB.basis),rfl⟩
  apply skew_grade_multiple hB hs _ hh
  have he := congrArg σ.toRingHom.mapMatrix (grade_skew hB)
  rw [map_mul,map_neg,map_mul] at he
  have hq : (Q.map ι).map σ = Q.map ι := Matrix.ext fun i j => map_ratCast σ (Q i j)
  change (X.map σ).transpose * (Q.map ι).map σ = -((Q.map ι).map σ * X.map σ) at he
  rwa [hq] at he

theorem rational_grade_multiple (hB : Polarized 0 a Q B) (hs : Shape a)
    (hr : Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup 0 a B hB.basis)) = 0) :
    ∃ (Y : Square 3 ℚ) (t : ℂ), t ≠ 0 ∧ Y.map ι = t • grade 0 a B := by
  let X := grade 0 a B
  by_cases hn : X = 0
  · exact ⟨0,1,one_ne_zero,by rw [one_smul,show grade 0 a B = 0 from hn];ext;simp⟩
  obtain ⟨i,j,hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext h)
  have he (k l : Fin 3) : ∃ q : ℚ, (q : ℂ) = (X i j)⁻¹ * X k l := by
    apply rational_of_fixed
    intro σ
    obtain ⟨t,ht⟩ := conjugate_grade_multiple hB hs hr σ
    have hu (u v) : σ (X u v) = t * X u v := congrArg (fun A : Mat 3 => A u v) ht
    have hn' : t ≠ 0 := by
      intro hz
      exact (map_ne_zero σ).mpr hij (by rw [hu,hz,zero_mul])
    rw [map_mul,map_inv₀,hu,hu,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel_left₀ hn']
  choose Y hY using he
  exact ⟨Y,_,inv_ne_zero hij,Matrix.ext hY⟩

end Rotation

end
end ZilberPink.Fuchsian.SpinSquare
