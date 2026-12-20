import ZilberPink.ClosedFamilyContinuityAdjoint

/-! For fixed labels each Hodge projector in weight zero is a finite linear combination of torus evaluations. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem part_interpolation (a : Fin r → ℤ) (p : ℤ) :
    ∃ n, ∃ z c : Fin n → ℂ, (∀ k, z k ≠ 0) ∧
      ∀ (B : Mat r), B.det ≠ 0 → parts a B p = ∑ k, c k • torusOperator 0 a B (z k) := by
  let f := fun i => (a i - p).natAbs
  let b := Finset.univ.sup f + 1
  obtain ⟨n,z,c,hz,h⟩ := torus_interpolation b
  let t := fun k => z k / star (z k)
  have ht (k : Fin n) : t k ≠ 0 := div_ne_zero (hz k) (by simpa using hz k)
  let d := fun k => c k * (t k ^ (-p-1) - t k ^ (-p))
  have he (i : Fin r) : ∑ k, d k * t k ^ a i = if p = a i then 1 else 0 := by
    have hb : (a i-p).natAbs < b := Nat.lt_succ_of_le (Finset.le_sup (f:=f) (Finset.mem_univ i))
    have hd (k : Fin n) : d k * t k ^ a i =
        c k * t k ^ (a i-p-1) - c k * t k ^ (a i-p) := by
      unfold d
      rw [mul_assoc,sub_mul,←zpow_add₀ (ht k),←zpow_add₀ (ht k),
        show -p-1+a i = a i-p-1 by omega,show -p+a i=a i-p by omega,mul_sub]
    simp only [hd,Finset.sum_sub_distrib,t,h (a i-p-1) (by omega) (by omega),h (a i-p) (by omega) (by omega)]
    split_ifs <;> first | omega | simp
  refine ⟨n,z,d,hz,fun B hB => ?_⟩
  have hc (i : Fin r) : (parts a B p).mulVec (B.col i) =
      (∑ k, d k • torusOperator 0 a B (z k)).mulVec (B.col i) := by
    have hi : B.col i ∈ piece a B (a i) := column_in_piece a B i
    have hz' (k) : (torusOperator 0 a B (z k)).mulVec (B.col i) = t k ^ a i • B.col i :=
      (weightZero_piece_iff hB _ _).mp hi _ (hz k)
    rw [parts_piece hB hi,Matrix.sum_mulVec]
    simp only [smul_mulVec,hz',smul_smul,←Finset.sum_smul,he,ite_smul,one_smul,zero_smul]
  have hm : parts a B p * B = (∑ k, d k • torusOperator 0 a B (z k)) * B := by
    ext i j
    exact congrFun (hc j) i
  simpa only [mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hB)] using congrArg (· * B⁻¹) hm

theorem weightZero_projectors {s : ℕ} (E : IntegralEmbedding r s) {b : Fin s → ℤ} {B : Mat s} {C : Mat r}
    (h : WeightZeroMap E.A b B a C) (hB : B.det ≠ 0) (hC : C.det ≠ 0) (p : ℤ) :
    parts b B p = E.L * parts a C p * E.A := by
  apply WeilHarmonic.matrix_eq_of_piece (a:=b) hB
  intro q v hv
  rw [parts_piece hB hv,←mulVec_mulVec,←mulVec_mulVec,parts_piece hC (h.maps_piece hB hC q hv)]
  split
  · rw [mulVec_mulVec,E.LA,one_mulVec]
  · rw [mulVec_zero]

end
end ZilberPink.Coordinates.ClosedFamily
