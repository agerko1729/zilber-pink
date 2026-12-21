import ZilberPink.BKUTorusGrade
import ZilberPink.PointGroupWords
import ZilberPink.ENAction

/-!
# Split operators depend only on the grading

The distinct labels have distinct grading eigenvalues. Any intertwiner
of the gradings therefore intertwines both split characters.
-/

namespace ZilberPink.Coordinates.RankZeroTorus

open Matrix Set
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B C X : Mat r}

theorem map_grade (w : ℤ) (a : Fin r → ℤ) (hB : B.det ≠ 0) (σ : ℂ ≃+* ℂ) :
    (grade w a B).map σ = grade w a (B.map σ) := by
  let L := diagonal (fun i => ((2*a i-w : ℤ) : ℂ))
  have he : L.map σ = L := by
    ext i j
    by_cases h : i = j
    · subst j
      simp only [L,Matrix.map_apply,diagonal_apply_eq,map_intCast]
    · simp [L,h]
  have hi : B⁻¹.map σ = (B.map σ)⁻¹ := EndHodge.map_inv σ.toRingHom hB
  change (B * L * B⁻¹).map σ = B.map σ * L * (B.map σ)⁻¹
  rw [Matrix.map_mul,Matrix.map_mul,he,hi]

theorem intertwine_split (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (h : grade w a B * X = X * grade w a C) (u v : ℂ) :
    splitOperator w a B u v * X = X * splitOperator w a C u v := by
  let Y := B⁻¹ * X * C
  let L := diagonal (fun i => ((2*a i-w : ℤ) : ℂ))
  let D := diagonal (fun i => u ^ a i * v ^ (w - a i))
  have hb := isUnit_iff_ne_zero.mpr hB
  have hc := isUnit_iff_ne_zero.mpr hC
  have he : L * Y = Y * L := by
    have hh := congrArg (fun T => B⁻¹ * T * C) h
    simpa only [grade,L,Y,mul_assoc,B.nonsing_inv_mul_cancel_left _ hb,
      C.nonsing_inv_mul hc,mul_one] using hh
  have hd : D * Y = Y * D := by
    ext i j
    simp only [D,diagonal_mul,mul_diagonal]
    by_cases hz : Y i j = 0
    · rw [hz,mul_zero,zero_mul]
    have hh := congrArg (fun T : Mat r => T i j) he
    simp only [L,diagonal_mul,mul_diagonal] at hh
    have ha : 2*a i-w = 2*a j-w :=
      Int.cast_injective (mul_right_cancel₀ hz (hh.trans (mul_comm _ _)))
    rw [show a i = a j by omega,mul_comm]
  have ht := congrArg (fun T => B * T * C⁻¹) hd
  simpa only [splitOperator,D,Y,mul_assoc,B.mul_nonsing_inv_cancel_left _ hb,
    C.mul_nonsing_inv hc,mul_one] using ht

theorem split_eq (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (h : grade w a B = grade w a C) (u v : ℂ) :
    splitOperator w a B u v = splitOperator w a C u v := by
  simpa only [mul_one,one_mul] using
    intertwine_split hB hC (X:=1) (w:=w) (a:=a) (by rw [mul_one,one_mul,h]) u v

theorem split_commute (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (h : Commute (grade w a B) (grade w a C)) (u v s t : ℂ) :
    Commute (splitOperator w a B u v) (splitOperator w a C s t) :=
  intertwine_split hB hB (intertwine_split hC hC h.symm.eq s t).symm u v

variable {Q : Matrix (Fin r) (Fin r) ℚ} (hB : Polarized w a Q B)
    (h₀ : Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB.basis)) = 0)

include hB h₀ in
theorem conjugate_commute (σ τ : ℂ ≃+* ℂ) :
    Commute (grade w a (B.map σ)) (grade w a (B.map τ)) := by
  let T := grade w a B
  let hG := rational_pointGroup w a B hB.basis
  have hh := hB.commute_grade_of_rank_zero h₀
    (hG.map_mem_lie (τ.trans σ.symm) (grade_mem_lie w a B hB.basis))
  have he : (T.map (τ.trans σ.symm)).map σ = T.map τ := by
    ext i j
    exact σ.apply_symm_apply _
  have ht := congrArg (fun X : Mat r => X.map σ) hh.eq
  change (T * T.map (τ.trans σ.symm)).map σ = (T.map (τ.trans σ.symm) * T).map σ at ht
  rw [Matrix.map_mul,Matrix.map_mul,he] at ht
  rw [←map_grade w a hB.basis,←map_grade w a hB.basis]
  exact ht

def orbit (T : Mat r) : Set (Mat r) := range fun σ : ℂ ≃+* ℂ => T.map σ

theorem finite_orbit {T : Mat r} (ha : ∀ i j, IsAlgebraic ℚ (T i j)) :
    (orbit T).Finite := by
  have h (i j) : (range fun σ : ℂ ≃+* ℂ => σ (T i j)).Finite := by
    obtain ⟨p,hp,hx⟩ := ha i j
    apply (Polynomial.finite_setOf_isRoot (Polynomial.map_ne_zero (f:=algebraMap ℚ ℂ) hp)).subset
    rintro _ ⟨σ,rfl⟩
    change (p.map (algebraMap ℚ ℂ)).eval (σ (T i j)) = 0
    rw [Polynomial.eval_map]
    change Polynomial.aeval (σ (T i j)) p = 0
    exact (Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom _ p).trans (by rw [hx,map_zero])
  apply (Set.Finite.pi' (fun i => Set.Finite.pi' (h i))).subset
  rintro _ ⟨σ,rfl⟩ i j
  exact ⟨σ,rfl⟩

end
end ZilberPink.Coordinates.RankZeroTorus
