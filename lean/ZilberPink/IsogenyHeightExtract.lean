import ZilberPink.IsogenyHeightKernel
import ZilberPink.IsogenyHeightWeil
import ZilberPink.EllipticFactorBracket

/-!
# Positive determinant obtained from a joint Lie basis

Each nonzero integral intertwiner respects the grading and
therefore the period lines. Positivity of the imaginary parts
forces its determinant to be positive.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open UpperCharts Factors

theorem det_pos_of_match {A : MatZ} (ha : A.map (Int.castRingHom ℂ) ≠ 0)
    {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (h : Matches (A.map (Int.castRingHom ℂ)) z w) :
    0 < A.det := by
  have hr : row A z 1 ≠ 0 := by
    intro he
    apply ha
    have hh (i : Fin 2) : row A z i = 0 := by
      fin_cases i
      · exact h.trans (by change w * row A z 1 = 0; rw [he,mul_zero])
      exact he
    ext i j
    have hk := congrArg Complex.im (hh i)
    have ht : (A i 0:ℝ) * z.im = 0 := by simpa [row,Complex.mul_im] using hk
    have hu : A i 0 = 0 := by exact_mod_cast (mul_eq_zero.mp ht).resolve_right hz.ne'
    fin_cases j
    · simp [hu]
    simpa [row,hu] using hh i
  have he : frac A z = w := (div_eq_iff hr).mpr h
  rw [← he,frac_im] at hw
  exact_mod_cast pos_of_mul_pos_left ((div_pos_iff_of_pos_right (Complex.normSq_pos.mpr hr)).mp hw) hz.le

theorem det_bound {A : MatZ} {H : ℝ} (h : ∀ i j, |(A i j:ℝ)| ≤ H) : (A.det:ℝ) ≤ 2*H^2 := by
  have hh (i j k l) : |(A i j:ℝ) * (A k l:ℝ)| ≤ H^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul (h _ _) (h _ _) (abs_nonneg _) ((abs_nonneg _).trans (h i j))
  rw [Matrix.det_fin_two,Int.cast_sub,Int.cast_mul,Int.cast_mul]
  linarith only [(abs_le.mp (hh 0 0 1 1)).2,(abs_le.mp (hh 0 1 1 0)).1]

variable {I : Type} {u : I → ℂ} {r : ℕ} {a : Fin r → ℤ} {H : Mat r} (P : Decomposition a H u)

def Indexed : Prop := ∀ i, ∃ e : Fin 2 → Fin r, ∀ T, (P.q i).l T = T.submatrix e e

theorem extract_match (hP : Indexed P) {D : Type} (S : D → Matrix (Fin r) (Fin r) ℤ)
    (hs : Submodule.span ℂ (Set.range (fun i => (S i).map (Int.castRingHom ℂ))) = P.J)
    {L : ℝ} (hL : 0 ≤ L) (hS : ∀ i j t, ‖(S i j t:ℂ)‖ ≤ L)
    {i j : I} (hij : Related (u i) (u j)) :
    ∃ N : ℕ, (N:ℝ) ≤ 2*((9*(1+2*L))^81)^2 ∧ BoundedMatch (u i) (u j) N := by
  choose e he using hP
  let A (i : I) (k : D) := (S k).submatrix (e i) (e i)
  let f := Int.castRingHom ℂ
  have hb (i k s t) : |(A i k s t:ℝ)| ≤ L := by
    rw [← Complex.norm_intCast]
    exact hS _ _ _
  have he' (i k) : (P.q i).l ((S k).map f) = (A i k).map f := (he i _).trans rfl
  obtain ⟨G,hG⟩ := hij
  have hn : G.l ≠ 0 := fun h => G.det_left_ne_zero (by rw [h,Matrix.det_fin_two]; simp)
  have hh (k) : G.l * (A i k).map f = (A j k).map f * G.l := by
    rw [← he',← he']
    apply P.lie_intertwines hG
    rw [← hs]
    exact Submodule.subset_span ⟨k,rfl⟩
  obtain ⟨U,hU,hv,hb'⟩ := exists_small_intertwiner _ _ hL (hb i) (hb j) hn hh
  let K := ((LinearMap.mulLeft ℂ (U.map f)).comp (P.q i).l - (LinearMap.mulRight ℂ (U.map f)).comp (P.q j).l).ker
  have hk : P.J ≤ K := by
    rw [← hs,Submodule.span_le]
    rintro _ ⟨k,rfl⟩
    change U.map f * (P.q i).l ((S k).map f) - (P.q j).l ((S k).map f) * U.map f = 0
    rw [he',he',← Matrix.map_mul,← Matrix.map_mul,hv,sub_self]
  have ht := hk (grade_mem_lie 1 a H P.basis)
  change U.map f * (P.q i).l (grade 1 a H) - (P.q j).l (grade 1 a H) * U.map f = 0 at ht
  rw [(P.compatible i).l_grade,(P.compatible j).l_grade,sub_eq_zero] at ht
  have hm := matches_of_grade (P.pos i) (P.pos j) ht
  have hd := det_pos_of_match hU (P.pos i) (P.pos j) hm
  let N := U.det.toNat
  have heN : U.det = (N:ℤ) := (Int.toNat_of_nonneg hd.le).symm
  have hN : 0 < N := by omega
  have h₁ := det_bound hb'
  rw [heN,Int.cast_natCast] at h₁
  exact ⟨N,h₁,N,hN,le_rfl,U,heN,hm⟩

end
end ZilberPink.Legendre.IsogenyHeight
