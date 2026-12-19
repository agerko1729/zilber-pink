import ZilberPink.CMClassPoints
import ZilberPink.RepresentativeObstruction
import ZilberPink.LieSubpower

/-!
# Integral Lie generators at an imaginary-quadratic period

The point Lie algebra preserves both conjugate period lines. The
identity and the nonscalar grading direction generate the full
two-dimensional diagonal algebra in this splitting.
-/

namespace ZilberPink.Legendre.CM

open UpperHalfPlane MatrixGroups
noncomputable section

open Coordinates UpperCharts
variable {z : ℂ} {m : ℕ} {a b c : ℤ}

def endo (a b c : ℤ) : MatZ := !![-b,-c;a,0]

private theorem grade_lower_ne (hz : 0 < z.im) : grade 1 label (splitting z) 1 0 ≠ 0 := by
  intro he
  have h₁ := congrFun (grade_piece 1 (polarized hz).basis ((UpperCharts.first z (star z) ![z,1]).mpr (by simp))) 1
  have h₀ := congrFun (grade_piece 1 (polarized hz).basis ((UpperCharts.second z (star z) ![star z,1]).mpr (by simp))) 1
  norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_two,he] at h₀ h₁
  rw [h₁] at h₀
  norm_num at h₀

theorem Equation.lie_formula (h : Equation m z a b c) {T : Mat 2}
    (hT : T ∈ lie (pointGroup 1 label (splitting z))) :
    (a:ℂ) • T = ((a:ℂ)*T 1 1) • (1 : Mat 2) + T 1 0 • (endo a b c).map (Int.castRingHom ℂ) := by
  let hG := rational_pointGroup 1 label (splitting z) (polarized h.upper).basis
  have hh := (lie_iff_quadratic h.upper).mpr (points_quadratic h.mem)
  let D := fun A : Mat 2 => (a:ℂ)*(A 0 0-A 1 1) + b*A 1 0
  let E := fun A : Mat 2 => (a:ℂ)*A 0 1 + c*A 1 0
  have he (A : Mat 2) (ha : A ∈ lieSpace hG) : D A*z + E A = 0 := by
    have ht := (parabolic_iff h.upper A).mp (hh ha)
    unfold D E
    linear_combination (a:ℂ)*ht + A 1 0 * h.root
  have h₁ := he T hT
  have h₂ : D T * star z + E T = 0 := by
    have ht := he _ (hG.map_mem_lie (starRingAut (R := ℂ)) hT)
    simpa [D,E,star_mul,mul_comm] using congrArg star ht
  have hz : z - star z ≠ 0 := by
    simpa [splitting,det_frame] using (polarized h.upper).basis
  have hv : D T = 0 := (mul_eq_zero.mp (show D T * (z-star z) = 0 by linear_combination h₁-h₂)).resolve_right hz
  rw [hv,zero_mul,zero_add] at h₁
  unfold D at hv
  unfold E at h₁
  ext i j
  fin_cases i <;> fin_cases j <;> simp [endo,Matrix.smul_apply]
  · linear_combination hv
  · linear_combination h₁
  · ring

theorem Equation.lie_span (h : Equation m z a b c) :
    Submodule.span ℂ ({1,(endo a b c).map (Int.castRingHom ℂ)} : Set (Mat 2)) =
      lieSpace (rational_pointGroup 1 label (splitting z) (polarized h.upper).basis) := by
  let L := lieSpace (rational_pointGroup 1 label (splitting z) (polarized h.upper).basis)
  let U := (endo a b c).map (Int.castRingHom ℂ)
  let S := Submodule.span ℂ ({1,U} : Set (Mat 2))
  have h₁ : (1 : Mat 2) ∈ L := one_mem_lie_of_weight_ne_zero (by norm_num) label _ (polarized h.upper).basis
  let T := grade 1 label (splitting z)
  have hT : T ∈ L := grade_mem_lie 1 label _ (polarized h.upper).basis
  have hU : U ∈ L := by
    apply (L.smul_mem_iff (grade_lower_ne h.upper)).mp
    have he := h.lie_formula hT
    rw [← sub_eq_iff_eq_add'] at he
    rw [← he]
    exact L.sub_mem (L.smul_mem _ hT) (L.smul_mem _ h₁)
  refine le_antisymm (Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨h₁,hU⟩)) ?_
  intro A hA
  apply (S.smul_mem_iff (Int.cast_ne_zero.mpr h.pos.ne' : (a:ℂ) ≠ 0)).mp
  rw [h.lie_formula hA]
  exact S.add_mem (S.smul_mem _ (Submodule.subset_span (by simp)))
    (S.smul_mem _ (Submodule.subset_span (by simp [U])))

theorem Equation.lie_bound (h : Equation m z a b c)
    (ha : |a| ≤ (m:ℤ)) (hb : |b| ≤ (m:ℤ)) (hc : |c| ≤ (m:ℤ)) :
    Tensor.PointLieSpanBound (polarized h.upper) m := by
  let T : Set MatZ := {1,endo a b c}
  refine ⟨T,Subtype.val,?_,?_⟩
  · rw [← h.lie_span,← Set.image_eq_range (fun A : MatZ => A.map (Int.castRingHom ℂ)) T]
    simp [T,Set.image_pair]
  rintro ⟨A,hA⟩ i j
  have hm : (1:ℝ) ≤ m := Nat.one_le_cast.mpr h.m_pos
  have hd {d : ℤ} (hd : |d| ≤ (m:ℤ)) : |(d:ℝ)| ≤ m := by
    rw [← Int.cast_abs]
    exact_mod_cast hd
  rcases hA with rfl | rfl
  · fin_cases i <;> fin_cases j <;> simp [hm]
  fin_cases i <;> fin_cases j <;> simp [endo,hd ha,hd hb,hd hc]

end
end ZilberPink.Legendre.CM
