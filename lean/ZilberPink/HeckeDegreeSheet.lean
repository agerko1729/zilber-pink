import ZilberPink.HeckeDegreeGrowth
import ZilberPink.HeckeDegreeDiagonal
import ZilberPink.IsogenyHeightIndex

/-!
# A diagonal parametrization at the least determinant
-/

namespace ZilberPink.Legendre.CM.HeckeDegree

open UpperHalfPlane MatrixGroups Delta IsogenyHeight
noncomputable section

private theorem frac_scaled (c : ℤ) (hc : c ≠ 0) (N : ℕ) (z : ℂ) :
    frac (c • diagonal N) z = z / N := by
  simpa [frac,row,diagonal] using mul_div_mul_left z (N : ℂ) (Int.cast_ne_zero.mpr hc : (c:ℂ) ≠ 0)

theorem sheet_correspondence {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im) :
    Correspondence N (sheet N z 0) (sheet N z 1) := by
  refine ⟨_,d_pos hN hz,rfl,diagonal N,diagonal_det N,?_⟩
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [sheet,frac,row,diagonal,hn]

theorem sheet_of_correspondence {n : ℕ} {x y : ℂ} (hn : 0 < n) (hxy : Correspondence n x y) :
    ∃ N : ℕ, 0 < N ∧ N ≤ n ∧ ∃ z : ℂ, 0 < z.im ∧ sheet N z = ![x,y] := by
  obtain ⟨z,hz,rfl,A,hA,rfl⟩ := hxy
  have hpos : 0 < A.det := hA.symm ▸ Nat.cast_pos.mpr hn
  obtain ⟨g,h,c,N,hc,hN,he⟩ := integral_normal_form A hpos
  have hd : (n : ℤ) = c^2 * (N:ℤ) := by
    have hh := congrArg Matrix.det he
    rw [Matrix.det_mul,Matrix.det_mul,g.property,h.property,hA,Matrix.det_smul,diagonal_det] at hh
    simpa using hh
  have hle : N ≤ n := by
    have hp : (1:ℤ) ≤ c^2 := by nlinarith
    have hh : (N:ℤ) ≤ (n:ℤ) := by rw [hd]; exact le_mul_of_one_le_left (by positivity) hp
    exact_mod_cast hh
  let u : ℍ := (h⁻¹) • (⟨z,hz⟩ : ℍ)
  have hu : frac h u = z := by rw [frac_smul]; simp [u]
  have hh : 0 < (h : MatZ).det := by rw [h.property]; exact zero_lt_one
  let t := (u:ℂ) / N
  have ht : 0 < t.im := by
    have hp := frac_pos (A:=diagonal N) (by rw [diagonal_det]; exact_mod_cast hN) u.im_pos
    simpa [frac,row,diagonal,t] using hp
  have he' : frac ((g:MatZ)*A) z = t := by
    rw [← hu,← frac_mul _ hh u.im_pos,he,frac_scaled c hc.ne']
  refine ⟨N,hN,hle,t,ht,?_⟩
  have ht' : (N:ℂ)*t = u := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')
  have hx : J ((N:ℂ)*t) = J z := by rw [ht',← hu,modular_J.frac h u.im_pos]
  have hy : J t = J (frac A z) := by rw [← he',modular_J.frac_mul g hpos hz]
  simp [sheet,hx,hy]

theorem sheet_of_index_pos {x y : ℂ} (h : 0 < matchIndex x y) :
    ∃ z : ℂ, 0 < z.im ∧ sheet (matchIndex x y) z = ![jInvariant x,jInvariant y] := by
  have hne : {n : ℕ | 0 < n ∧ Correspondence n (jInvariant x) (jInvariant y)}.Nonempty := by
    by_contra he
    simp [matchIndex,Set.not_nonempty_iff_eq_empty.mp he] at h
  obtain ⟨N,hN,hle,z,hz,he⟩ := sheet_of_correspondence h (Nat.sInf_mem hne).2
  have ht := sheet_correspondence hN hz
  rw [he] at ht
  have hle' : matchIndex x y ≤ N := Nat.sInf_le ⟨hN,ht⟩
  rw [le_antisymm hle hle'] at he
  exact ⟨z,hz,he⟩

end
end ZilberPink.Legendre.CM.HeckeDegree
