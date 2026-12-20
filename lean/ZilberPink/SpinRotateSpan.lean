import ZilberPink.SpinRotateTangent

/-! Two infinitesimal isometries generate each off-diagonal matrix unit. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Rotation

local notation "ι" => algebraMap ℚ ℂ
variable {Q : Square 3 ℚ} {U : Set (Mat 3)}
    (hd : Q.det ≠ 0) (hs : Q.transpose = Q) (ho : IsOpen U)
include hd hs ho

private theorem skew_pair {A B : Square 3 ℚ} (hA : A.transpose = -A) (hB : B.transpose = -B)
    {T : Mat 3} (ht : T ∈ space Q U) : (A * B).map ι * T ∈ space Q U := by
  have hu := isUnit_iff_ne_zero.mpr hd
  have h₁ : (A * Q).transpose * Q = -(Q * (A * Q)) := by
    simp only [transpose_mul,hs,hA,mul_neg,neg_mul,mul_assoc]
  have h₂ : (Q⁻¹ * B).transpose * Q = -(Q * (Q⁻¹ * B)) := by
    simp only [transpose_mul,transpose_nonsing_inv,hs,hB,mul_assoc,Q.nonsing_inv_mul hu,
      mul_one,Q.mul_nonsing_inv_cancel_left _ hu]
  have h := skew_mul ho h₁ (skew_mul ho h₂ ht)
  rwa [← mul_assoc,← Matrix.map_mul,mul_assoc,Q.mul_nonsing_inv_cancel_left _ hu] at h

private theorem unit_off {i j : Fin 3} (hij : i ≠ j) {T : Mat 3} (ht : T ∈ space Q U) :
    single i j (1:ℂ) * T ∈ space Q U := by
  obtain ⟨k,hik,hjk⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
    by_cases h : i ≠ 0 ∧ j ≠ 0
    · exact ⟨0,h⟩
    by_cases e : i ≠ 1 ∧ j ≠ 1
    · exact ⟨1,e⟩
    exact ⟨2,by omega,by omega⟩
  let J := fun i j : Fin 3 => single i j (1:ℚ) - single j i 1
  have he (i j : Fin 3) : (J i j).transpose = -J i j := by simp [J]
  have h := skew_pair hd hs ho (he i k) (he k j) ht
  have hprod : J i k * J k j = single i j 1 := by
    simp only [J,sub_mul,mul_sub,single_mul_single_same,single_mul_single_of_ne _ _ _ _ hik,
      single_mul_single_of_ne _ _ _ _ hij,single_mul_single_of_ne _ _ _ _ hjk.symm,one_mul,sub_zero]
  rw [hprod] at h
  simpa using h

private theorem unit_all (i j : Fin 3) {T : Mat 3} (ht : T ∈ space Q U) :
    single i j (1:ℂ) * T ∈ space Q U := by
  by_cases he : i = j
  · subst j
    obtain ⟨k,hk⟩ := exists_ne i
    have h := unit_off hd hs ho hk.symm (unit_off hd hs ho hk ht)
    rwa [← mul_assoc,single_mul_single_same,one_mul] at h
  exact unit_off hd hs ho he ht

theorem space_eq_top (hn : (patch Q U).Nonempty) : space Q U = ⊤ := by
  obtain ⟨R,hR⟩ := hn
  have h (T : Mat 3) : T * R.l ∈ space Q U := by
    rw [matrix_eq_sum_single T,Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Finset.sum_mul]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [show single i j (T i j) = T i j • single i j (1:ℂ) by rw [smul_single,smul_eq_mul,mul_one],
      Matrix.smul_mul]
    exact Submodule.smul_mem _ _ (unit_all hd hs ho i j (in_space hR))
  exact top_unique (fun T _ => by simpa [mul_assoc,R.vl] using h (T * R.v))

theorem basis_of_open (hn : (patch Q U).Nonempty) :
    ∃ b : Fin 9 → RationalChange 3, (∀ i, b i ∈ patch Q U) ∧
      Submodule.span ℂ (range (fun i => (b i).l)) = ⊤ := by
  let S := (fun R : RationalChange 3 => R.l) '' patch Q U
  have he : Submodule.span ℂ S = ⊤ := space_eq_top hd hs ho hn
  have hb := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  rw [he,finrank_top,show Module.finrank ℂ (Mat 3) = 9 by simp [Mat,Module.finrank_matrix]] at hb
  obtain ⟨a,ha,ht,_⟩ := hb
  choose b hb hba using ha
  exact ⟨b,hb,by rwa [show (fun i => (b i).l) = a from funext hba]⟩

end Rotation

end
end ZilberPink.Fuchsian.SpinSquare
