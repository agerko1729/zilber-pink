import ZilberPink.GroupRigidityTrace

/-! Local innerness descends from a positive power of a meridian by averaging. -/

namespace ZilberPink.GroupRigidity

open Set Filter Function Matrix Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open Fuchsian.Physical

theorem rationalAction_unipotent {T : Mat r} {n : ℕ} (h : (T-1)^n = 0) :
    rationalAction T.mulVecLin := by
  apply rationalAction_of_spectrum
  intro x t hx ht
  have he : (T-1).mulVec x = (t-1) • x := by
    rw [sub_mulVec,one_mulVec,sub_smul,one_smul,←ht]
    rfl
  have hg (i : ℕ) : ((T-1)^i).mulVec x = (t-1)^i • x := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',←mulVec_mulVec,ih,mulVec_smul,he,smul_smul,pow_succ]
  have hv := hg n
  rw [h,zero_mulVec] at hv
  have hf : t = 1 := by
    by_contra hn
    exact smul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hn)) hx hv.symm
  exact ⟨1,by simpa using hf⟩

theorem local_unipotent (δ : ArithmeticDerivation) {T : Mat r} {n : ℕ} (hd : T.det ≠ 0)
    (h : (T-1)^n = 0) : ∃ X, δ.logMatrix T = X - T * X * T⁻¹ := by
  obtain ⟨B,hB,he⟩ := basis_of_rationalAction (rationalAction_unipotent h)
  have hb := isUnit_iff_ne_zero.mpr hB
  have hs : Similar (B⁻¹*T*B) T := ⟨B,hB,by rw [mul_assoc,B.mul_nonsing_inv_cancel_left _ hb]⟩
  refine local_coboundary δ hs.symm ?_ fun i j => ?_
  · rw [det_mul,det_mul]
    exact mul_ne_zero (mul_ne_zero (B.isUnit_nonsing_inv_det hb).ne_zero hd) hB
  obtain ⟨q,hq⟩ := he i j
  rw [hq]
  exact isAlgebraic_algebraMap q

theorem local_of_power {G : Type} [Group G] (ρ : G →* Mat r) (u : G → Vec r)
    (hu : ∀ g h, u (g*h) = u g + (ρ g).mulVec (u h)) (t : G) {n : ℕ} (hn : 0 < n)
    (h : ∃ x, u (t^n) = x - (ρ (t^n)).mulVec x) : ∃ x, u t = x - (ρ t).mulVec x := by
  obtain ⟨x,hx⟩ := h
  let f (i : ℕ) := u (t^i) + (ρ (t^i)).mulVec x
  have he : f 0 = f n := by simp [f,hx,Scott.cocycle_one ρ u hu]
  have ht (i : ℕ) : f (i+1) = u t + (ρ t).mulVec (f i) := by
    simp only [f,pow_succ',hu,map_mul,mulVec_add,mulVec_mulVec,add_assoc]
  let v := ∑ i ∈ Finset.range n, f i
  have hg : (n:ℂ) • u t + (ρ t).mulVec v = v := by
    have hh := (Finset.sum_range_succ' f n).symm.trans (Finset.sum_range_succ f n)
    rw [he] at hh
    have hb := add_right_cancel hh
    change _ + (ρ t).mulVecLin (∑ i ∈ Finset.range n, f i) = _
    simpa only [ht,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,Nat.cast_smul_eq_nsmul,
      map_sum,mulVecLin_apply,v] using hb
  refine ⟨(n:ℂ)⁻¹ • v,?_⟩
  rw [mulVec_smul,←smul_sub,←eq_sub_iff_add_eq.mpr hg,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne')]

end
end ZilberPink.GroupRigidity
