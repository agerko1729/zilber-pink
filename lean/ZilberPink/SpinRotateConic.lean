import ZilberPink.SpinGraphShape
import ZilberPink.FMForm

/-! On a ternary Hodge conic the highest and middle coordinates determine the lowest locally. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Rotation

variable {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {B : Mat 3}

structure Indices (a : Fin 3 → ℤ) where
  i : Fin 3
  j : Fin 3
  k : Fin 3
  hi : a i = 1
  hj : a j = 0
  hk : a k = -1

theorem exists_indices (hB : Polarized 0 a Q B) (hs : Shape a) : Nonempty (Indices a) := by
  obtain ⟨i,hi⟩ := hs.top
  obtain ⟨k,hk⟩ := hB.exists_complement i
  obtain ⟨τ,hτ⟩ := JointCusp.StepFrame.complementary a hB
  have he := Equiv.sum_comp τ a
  simp only [hτ,Fin.sum_univ_three] at he
  have hm : ∃ j, a j = 0 := by
    by_contra! hn
    have h (j) : a j = 1 ∨ a j = -1 := by
      have := hs.lo j
      have := hs.hi j
      have := hn j
      omega
    have := h 0
    have := h 1
    have := h 2
    omega
  obtain ⟨j,hj⟩ := hm
  exact ⟨⟨i,j,k,hi,hj,by omega⟩⟩

variable (J : Indices a)

theorem Indices.cases (l : Fin 3) : l = J.i ∨ l = J.j ∨ l = J.k := by
  have h₁ : J.i ≠ J.j := by intro h; simpa [h,J.hj] using J.hi
  have h₂ : J.i ≠ J.k := by intro h; simpa [h,J.hk] using J.hi
  have h₃ : J.j ≠ J.k := by intro h; simpa [h,J.hk] using J.hj
  omega

private theorem sum_indices (f : Fin 3 → ℂ) : ∑ l, f l = f J.i + (f J.j + f J.k) := by
  have h₁ : J.i ≠ J.j := by intro h; simpa [h,J.hj] using J.hi
  have h₂ : J.i ≠ J.k := by intro h; simpa [h,J.hk] using J.hi
  have h₃ : J.j ≠ J.k := by intro h; simpa [h,J.hk] using J.hj
  have he : Finset.univ = {J.i,J.j,J.k} := by ext l; simp [J.cases l]
  simp [he,h₁,h₂,h₃]

def component (B : Mat 3) (i : Fin 3) : Vec 3 →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap ((LinearMap.proj i).comp B⁻¹.mulVecLin)

theorem Indices.ext_vec (hB : B.det ≠ 0) {x y : Vec 3}
    (hi : component B J.i x = component B J.i y)
    (hj : component B J.j x = component B J.j y)
    (hk : component B J.k x = component B J.k y) : x = y := by
  have h : B⁻¹.mulVec x = B⁻¹.mulVec y := by
    funext l
    rcases J.cases l with rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact hk
  simpa [mulVec_mulVec,B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB)] using congrArg B.mulVec h

theorem Indices.top (hB : B.det ≠ 0) {v : Vec 3} (hn : v ≠ 0) (hp : v ∈ piece a B 1) :
    component B J.i v ≠ 0 ∧ component B J.j v = 0 ∧ component B J.k v = 0 := by
  have h := (FiniteMonodromy.mem_columns hB _ _).mp hp
  have hj : component B J.j v = 0 := h J.j (by simp [J.hj])
  have hk : component B J.k v = 0 := h J.k (by simp [J.hk])
  exact ⟨fun hi => hn (J.ext_vec hB (by simp [hi]) (by simp [hj]) (by simp [hk])),hj,hk⟩

theorem Indices.conic_ne (hB : Polarized 0 a Q B) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ v, pairing Q v v = 0 →
      component B J.i v * component B J.k v = c * component B J.j v ^ 2 := by
  let G := gram Q B
  have hs : G.transpose = G := by
    have he : (Q.map (algebraMap ℚ ℂ)).transpose = Q.map (algebraMap ℚ ℂ) :=
      congrArg (fun A : Square 3 ℚ => A.map (algebraMap ℚ ℂ)) hB.symmetric_three
    simp only [G,gram,transpose_mul,transpose_transpose,he,mul_assoc]
  have hd : G.det ≠ 0 := by
    simp only [G,gram,det_mul,det_transpose]
    have h : (Q.map (algebraMap ℚ ℂ)).det ≠ 0 := by
      change ((algebraMap ℚ ℂ).mapMatrix Q).det ≠ 0
      rw [← RingHom.map_det,map_ne_zero]
      exact hB.nondegenerate
    exact mul_ne_zero (mul_ne_zero hB.basis h) hB.basis
  have hz {l m} (h : a l + a m ≠ 0) : G l m = 0 := gram_zero hB h
  have h₁ : G J.i J.i = 0 := hz (by simp [J.hi])
  have h₂ : G J.i J.j = 0 := hz (by simp [J.hi,J.hj])
  have h₃ : G J.j J.k = 0 := hz (by simp [J.hj,J.hk])
  have h₄ : G J.k J.k = 0 := hz (by simp [J.hk])
  have hs' (l m) : G m l = G l m := congrFun (congrFun hs l) m
  have hn : G J.i J.k ≠ 0 := by
    intro hh
    apply hd
    apply det_eq_zero_of_row_eq_zero J.i
    intro l
    rcases J.cases l with rfl | rfl | rfl <;> assumption
  have hm : G J.j J.j ≠ 0 := by
    intro hh
    apply hd
    apply det_eq_zero_of_row_eq_zero J.j
    intro l
    rcases J.cases l with rfl | rfl | rfl
    · exact (hs' J.i J.j).trans h₂
    · exact hh
    · exact h₃
  refine ⟨-G J.j J.j / (2 * G J.i J.k),
    div_ne_zero (neg_ne_zero.mpr hm) (mul_ne_zero (by norm_num) hn),fun v hv => ?_⟩
  let u := B⁻¹.mulVec v
  have hu : B.mulVec u = v := by
    simp [u,mulVec_mulVec,B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB.basis)]
  rw [← hu,pairing_eq_dotProduct,Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,
    ← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec] at hv
  change u ⬝ᵥ G.mulVec u = 0 at hv
  simp only [mulVec,dotProduct,sum_indices J,hs' J.i J.j,hs' J.i J.k,hs' J.j J.k,
    h₁,h₂,h₃,h₄,zero_mul,zero_add,add_zero] at hv
  change u J.i * u J.k = -G J.j J.j / (2 * G J.i J.k) * u J.j ^ 2
  rw [div_mul_eq_mul_div,eq_div_iff (mul_ne_zero (by norm_num) hn)]
  linear_combination hv

theorem Indices.conic (hB : Polarized 0 a Q B) :
    ∃ c : ℂ, ∀ v, pairing Q v v = 0 →
      component B J.i v * component B J.k v = c * component B J.j v ^ 2 := by
  obtain ⟨c,_,hc⟩ := J.conic_ne hB
  exact ⟨c,hc⟩

end Rotation

end
end ZilberPink.Fuchsian.SpinSquare
