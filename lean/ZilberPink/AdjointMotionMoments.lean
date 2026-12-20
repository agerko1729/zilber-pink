import ZilberPink.AdjointMotionPowers
import ZilberPink.HiggsScalarLogarithm

/-! Finite power sums detect the arithmetic derivative of every spectral value. -/

namespace ZilberPink.AdjointMotion

open Set Function Matrix Coordinates Module
noncomputable section

variable {r : ℕ} {A : Mat r} (δ : ArithmeticDerivation)

def moments (A : Mat r) : Vec r := fun i => (A^(i.val+1)).trace

private theorem moments_detect (f : Fin r → ℂ) (g : ℂ → ℂ)
    (h : ∀ k < r, ∑ i, f i ^ k * g (f i) = 0) (j : Fin r) : g (f j) = 0 := by
  classical
  let p := fun (s : Finset (Fin r)) (x : ℂ) => ∏ l ∈ s, (x - f l)
  have ht (s : Finset (Fin r)) (k : ℕ) (hk : k + s.card < r) :
      ∑ i, f i ^ k * g (f i) * p s (f i) = 0 := by
    induction s using Finset.induction_on generalizing k with
    | empty => simpa [p] using h k (by simpa using hk)
    | insert l s hl ih =>
      rw [Finset.card_insert_of_notMem hl] at hk
      have he (i) : f i ^ k * g (f i) * p (insert l s) (f i) =
          f i ^ (k+1) * g (f i) * p s (f i) - f l * (f i ^ k * g (f i) * p s (f i)) := by
        simp only [p,Finset.prod_insert hl]
        ring
      simp only [he,Finset.sum_sub_distrib,←Finset.mul_sum,ih (k+1) (by omega),ih k (by omega),mul_zero,sub_zero]
  let s := Finset.univ.filter (fun i => f j ≠ f i)
  let t := Finset.univ.filter (fun i => f j = f i)
  have hlt : s.card < r := by
    have hne : s ≠ Finset.univ := fun he => by
      have hj : j ∈ s := he.symm ▸ Finset.mem_univ j
      exact (Finset.mem_filter.mp hj).2 rfl
    simpa using Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,hne⟩)
  have hz := ht s 0 (by simpa using hlt)
  simp only [pow_zero,one_mul] at hz
  have he : ∑ i ∈ t, g (f j) * p s (f j) = 0 := by
    rw [←hz,show t = Finset.univ.filter _ from rfl,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with h
    · rw [h]
    have hn : p s (f i) = 0 := Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩) (sub_self _)
    rw [hn,mul_zero]
  have hj : t.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,rfl⟩⟩
  have hp : p s (f j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (Finset.mem_filter.mp hi).2
  rw [Finset.sum_const,nsmul_eq_mul] at he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hj.card_ne_zero))).resolve_right hp

theorem Frame.diag_killed (F : Frame A) (h : ∀ i, δ (moments A i) = 0) (j : Fin r) : δ (F.diag j) = 0 := by
  apply moments_detect F.diag δ _ j
  intro k hk
  have ht := h ⟨k,hk⟩
  simp only [moments,F.power_trace,map_sum,δ.leibniz_pow,Nat.add_sub_cancel,smul_eq_mul,
    nsmul_eq_mul,←Finset.mul_sum] at ht
  exact (mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))

theorem inner_of_moments (hd : A.det ≠ 0) (h : ∀ i, δ (moments A i) = 0) :
    ∃ X, δ.logMatrix A = X - A * X * A⁻¹ := by
  obtain ⟨F⟩ := exists_frame A
  let B := F.reduced 1
  have hz : δ.mat B = 0 := by
    ext i j
    change δ (F.reduced (0+1) i j) = 0
    rcases F.reduced_step j with he|⟨l,_,he⟩
    · rw [he,F.reduced_zero,one_apply]
      split_ifs <;> simp [F.diag_killed δ h]
    rw [he,F.reduced_zero,one_apply,one_apply]
    split_ifs <;> simp [F.diag_killed δ h]
  have hi := isUnit_iff_ne_zero.mpr F.det
  have hb : B.det ≠ 0 := by
    simp only [B,Frame.reduced,pow_one,det_mul]
    exact mul_ne_zero (mul_ne_zero (F.B.isUnit_nonsing_inv_det hi).ne_zero hd) F.det
  have he : A * F.B = F.B * B := by
    simp only [B,Frame.reduced,pow_one,mul_assoc,F.B.mul_nonsing_inv_cancel_left _ hi]
  have hh := congrArg δ.logMatrix he
  have h₀ : δ.logMatrix B = 0 := by rw [ArithmeticDerivation.logMatrix,hz,zero_mul]
  rw [δ.logMatrix_mul F.det,δ.logMatrix_mul hb,h₀,mul_zero,zero_mul,add_zero] at hh
  exact ⟨δ.logMatrix F.B,eq_sub_iff_add_eq.mpr hh⟩

end
end ZilberPink.AdjointMotion
