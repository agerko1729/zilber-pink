import ZilberPink.EllipticFactorRank

/-!
# Lie projections supported on a single non-CM class

The support intersection argument isolates a strictly lowering
direction. Its complex conjugate gives a raising direction.
Their bracket supplies the third traceless direction.
-/

namespace ZilberPink.Legendre.Factors.Decomposition

open Coordinates Coupled UpperCharts
noncomputable section

variable {r : ℕ} {I : Type} {a : Fin r → ℤ} {H : Mat r} {u : I → ℂ} (P : Decomposition a H u)

include P in
theorem related_active {i j : I} (hi : ¬QuadraticSlope (u i)) (h : Related (u j) (u i)) :
    ¬QuadraticSlope (u j) := by
  obtain ⟨v,hv,hn⟩ := (P.active i).mp hi
  exact (P.active j).mpr ⟨v,hv,mt ((P.related_iff j i hi).mp h v hv) hn⟩

private def flip : Mat 2 := !![0,1;1,0]

private theorem conjugate_lower {t c : ℂ} (ht : 0 < t.im) {X : Mat 2}
    (h : unrot (splitting t) X = N c) :
    unrot (splitting t) (X.map (starRingEnd ℂ)) = (N (star c)).transpose := by
  let S := splitting t
  have hs : IsUnit S.det := isUnit_iff_ne_zero.mpr (polarized ht).basis
  let σ := starRingEnd ℂ
  have ht' : X*S = S*N c := by
    rw [← h]
    change X*S = S*(S⁻¹*X*S)
    rw [← mul_assoc,← mul_assoc,S.mul_nonsing_inv hs,one_mul]
  have hu : S.map σ * flip = S := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S,splitting,frame,σ,flip,Matrix.mul_apply,Fin.sum_univ_two]
  have hn : (N c).map σ * flip = flip * (N (star c)).transpose := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N,σ,flip,Matrix.mul_apply,Fin.sum_univ_two]
  have he := congrArg (fun T : Mat 2 => T.map σ * flip) ht'
  dsimp only at he
  rw [Matrix.map_mul,Matrix.map_mul,mul_assoc,hu,mul_assoc,hn,← mul_assoc,hu] at he
  change S⁻¹*X.map σ*S = _
  rw [mul_assoc,he,← mul_assoc,S.nonsing_inv_mul hs,one_mul]

private theorem expand_free {X : Mat 2} (hx : X.trace = 0) :
    X = X 0 0 • br (N 1).transpose (N 1) + X 0 1 • (N 1).transpose + X 1 0 • N 1 := by
  simp [Matrix.trace,Fin.sum_univ_two] at hx
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [br,Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_apply,Matrix.add_apply,Matrix.transpose_apply,
      Fin.sum_univ_two] <;> simp [N]
  linear_combination hx

theorem isolate_traceless [Finite I] {i : I} (hi : ¬QuadraticSlope (u i)) (X : Mat 2) (hX : X.trace = 0) :
    ∃ T ∈ P.J, (P.q i).l T = X ∧ ∀ j, ¬Related (u j) (u i) → (P.q j).l T = 0 := by
  classical
  letI := Fintype.ofFinite I
  let s := Finset.univ.filter fun j => ¬Related (u j) (u i)
  have hs (j) (hj : j ∈ s) : ∃ v ∈ P.directions, v i ≠ 0 ∧ v j = 0 := by
    have h := mt (P.related_iff j i hi).mpr (Finset.mem_filter.mp hj).2
    push Not at h
    obtain ⟨v,hv,hj,hi⟩ := h
    exact ⟨v,hv,hi,hj⟩
  obtain ⟨v,hv,hvi,hvs⟩ := P.intersects.separate ((P.active i).mp hi) s hs
  obtain ⟨Y,hY,hy⟩ := P.lift_lower hv
  let A := (8*v i)⁻¹ • Y
  have ha : A ∈ P.J := P.J.smul_mem _ hY
  have hca : P.coord i A = N 1 := by
    unfold A
    rw [map_smul,hy]
    ext j k
    fin_cases j <;> fin_cases k <;> simp [N]
    field_simp
  let B := A.map (starRingEnd ℂ)
  have hb : B ∈ P.J := (rational_pointGroup 1 a H P.basis).conj_mem_lie ha
  have he (j) : (P.q j).l B = ((P.q j).l A).map (starRingEnd ℂ) :=
    (P.q j).l_map (starRingAut (R := ℂ)) A
  have hcb : P.coord i B = (N 1).transpose := by
    rw [coord,LinearMap.comp_apply,he]
    simpa only [star_one] using conjugate_lower (P.pos i) hca
  let C := unrot (splitting (u i)) X
  have hd := (polarized (P.pos i)).basis
  have hc : C.trace = 0 := by
    change ((splitting (u i))⁻¹*X*splitting (u i)).trace = 0
    rw [Matrix.trace_mul_comm,← mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mul,hX]
  let T := C 0 0 • bracket B A + C 0 1 • B + C 1 0 • A
  have ht : T ∈ P.J := P.J.add_mem (P.J.add_mem (P.J.smul_mem _ (P.bracket_mem hb ha)) (P.J.smul_mem _ hb))
    (P.J.smul_mem _ ha)
  have hl (j) : P.coord j T = C 0 0 • br (P.coord j B) (P.coord j A) +
      C 0 1 • P.coord j B + C 1 0 • P.coord j A := by
    simp only [T,map_add,map_smul,P.coord_bracket j hb ha]
  have hr (j) (W) : (P.q j).l W = rot (splitting (u j)) (P.coord j W) :=
    (rot_unrot (polarized (P.pos j)).basis _).symm
  refine ⟨T,ht,?_,fun j hj => ?_⟩
  · rw [hr,hl,hca,hcb,← expand_free hc]
    exact rot_unrot hd X
  have hz : P.coord j A = 0 := by
    unfold A
    rw [map_smul,hy,hvs j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩),mul_zero]
    have : N 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [N]
    rw [this,smul_zero]
  have hw : P.coord j B = 0 := by
    rw [coord,LinearMap.comp_apply,he,hr j A,hz,map_zero,Matrix.map_zero _ (map_zero _),map_zero]
  rw [hr,hl,hz,hw]
  simp [br]

end
end ZilberPink.Legendre.Factors.Decomposition
