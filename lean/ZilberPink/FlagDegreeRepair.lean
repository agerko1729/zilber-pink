import ZilberPink.PlaneFlagCorrect

/-!
# Removing determinant zeros without increasing the degree

The column operation of PlaneFlagCorrect is recorded here
with its effect on the maximal entry degree.
-/

namespace ZilberPink.Coordinates.PlaneFlag

open Filter Polynomial PlaneBundle
noncomputable section
variable {r m : ℕ} {a : Fin r → ℤ} {B : PolMat r} {H : ℂ → Mat r}

theorem Adapted.decrease_bounded (h : Adapted a H B) (hb : ∀ i j, (B i j).natDegree ≤ m)
    (hn : B.det ≠ 0) {z : ℂ} (hz : (evaluate B z).det = 0) :
    ∃ D : PolMat r, (∀ i j, (D i j).natDegree ≤ m) ∧ Adapted a H D ∧ D.det ≠ 0 ∧ D.det.natDegree < B.det.natDegree := by
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  obtain ⟨j,hj,hm⟩ := min_nonzero a hv
  let w := fun i => ∑ k, B i k * C (v k)
  have hw (i) (t : ℂ) : (w i).eval t = (evaluate B t).mulVec v i := by
    simp only [w,eval_finsetSum,eval_mul,eval_C]
    rfl
  have hd (i) : X - C z ∣ w i := dvd_iff_isRoot.mpr ((hw i z).trans (congrFun he i))
  choose s hs using hd
  let u := fun t i => (s i).eval t
  have hu (t : ℂ) : (t-z) • u t = (evaluate B t).mulVec v := by
    ext i
    rw [← hw,hs]
    simp only [Pi.smul_apply,smul_eq_mul,u,eval_mul,eval_sub,eval_X,eval_C]
  let D := B.updateCol j s
  have hD (t : ℂ) : evaluate D t = (evaluate B t).updateCol j (u t) := by
    ext i k
    simp only [evaluate,D,Matrix.map_apply,Matrix.updateCol_apply]
    split <;> rfl
  have ht : (X-C z)*D.det = C (v j)*B.det := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,eval_mul,eval_sub,eval_X,eval_C,eval_C,← evaluate_det,← evaluate_det,hD,
      ← Matrix.det_updateCol_smul,hu,Atlas.RegularMatrix.update_mulVec]
  have h' : D.det ≠ 0 := right_ne_zero_of_mul (ht.trans_ne (mul_ne_zero (C_ne_zero.mpr hj) hn))
  have hbound (i k) : (D i k).natDegree ≤ m := by
    simp only [D,Matrix.updateCol_apply]
    split
    · have ht : (w i).natDegree ≤ m := by
        apply natDegree_sum_le_of_forall_le
        intro l _
        rw [mul_comm]
        exact (natDegree_C_mul_le ..).trans (hb i l)
      by_cases hn : s i = 0
      · simp [hn]
      rw [hs,natDegree_mul (X_sub_C_ne_zero _) hn] at ht
      omega
    exact hb i k
  refine ⟨D,hbound,?_,h',?_⟩
  · filter_upwards [h,eventually_cofinite_ne z] with t ha ht
    rw [hD]
    exact ha.update (hu t) (sub_ne_zero.mpr ht) hm
  have hg := congrArg natDegree ht
  rw [natDegree_mul (X_sub_C_ne_zero z) h',natDegree_X_sub_C,natDegree_C_mul hj] at hg
  omega

theorem Adapted.correct_bounded (h : Adapted a H B) (hb : ∀ i j, (B i j).natDegree ≤ m)
    (hn : B.det ≠ 0) :
    ∃ D : PolMat r, (∀ i j, (D i j).natDegree ≤ m) ∧ Adapted a H D ∧ ∀ z, (evaluate D z).det ≠ 0 := by
  suffices hg : ∀ n : ℕ, ∀ T : PolMat r, T.det.natDegree = n → (∀ i j, (T i j).natDegree ≤ m) →
      Adapted a H T → T.det ≠ 0 →
      ∃ D : PolMat r, (∀ i j, (D i j).natDegree ≤ m) ∧ Adapted a H D ∧ ∀ z, (evaluate D z).det ≠ 0 from hg _ B rfl hb h hn
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T ht hb hf hi
    by_cases he : ∀ z, (evaluate T z).det ≠ 0
    · exact ⟨T,hb,hf,he⟩
    push Not at he
    obtain ⟨z,hz⟩ := he
    obtain ⟨D,hb',hD,hd,h'⟩ := hf.decrease_bounded hb hi hz
    exact ih _ (h'.trans_eq ht) D rfl hb' hD hd

end
end ZilberPink.Coordinates.PlaneFlag
