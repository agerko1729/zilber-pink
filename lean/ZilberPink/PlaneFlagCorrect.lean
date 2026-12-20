import ZilberPink.PlaneFlagGlue
import ZilberPink.PlaneFlagNumerator
import ZilberPink.PlaneBundleExtract

/-!
# Removing determinant zeros of a polynomial matrix respecting a flag

A linear dependence among the columns allows a division by a
linear polynomial. Replacing a column of minimal level in the
support of the dependence preserves the filtration.
-/

namespace ZilberPink.Coordinates.PlaneFlag

open Set Filter Polynomial PlaneBundle
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {B : PolMat r} {H : ℂ → Mat r}

def Adapted (a : Fin r → ℤ) (H : ℂ → Mat r) (B : PolMat r) : Prop :=
  ∀ᶠ t in cofinite, Upper a ((H t)⁻¹ * evaluate B t)

theorem Upper.update {A K : Mat r} (h : Upper a (A * K)) {j : Fin r} {u v : Vec r} {c : ℂ}
    (hu : c • u = K.mulVec v) (hc : c ≠ 0) (hv : ∀ i, v i ≠ 0 → a j ≤ a i) :
    Upper a (A * K.updateCol j u) := by
  rw [mul_updateCol]
  intro i k hik
  rw [Matrix.updateCol_apply]
  by_cases hk : k = j
  · subst k
    rw [if_pos rfl]
    have he : c • A.mulVec u = (A*K).mulVec v := by rw [← Matrix.mulVec_smul,hu,Matrix.mulVec_mulVec]
    apply (mul_eq_zero.mp ?_).resolve_left hc
    change (c • A.mulVec u) i = 0
    rw [he]
    change (∑ l, (A*K) i l * v l) = 0
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : v l = 0
    · exact mul_eq_zero_of_right _ hl
    exact mul_eq_zero_of_left (h i l (hik.trans_le (hv l hl))) _
  rw [if_neg hk,h i k hik]

theorem Adapted.decrease (h : Adapted a H B) (hn : B.det ≠ 0) {z : ℂ} (hz : (evaluate B z).det = 0) :
    ∃ D : PolMat r, Adapted a H D ∧ D.det ≠ 0 ∧ D.det.natDegree < B.det.natDegree := by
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
  refine ⟨D,?_,h',?_⟩
  · filter_upwards [h,eventually_cofinite_ne z] with t ha ht
    rw [hD]
    exact ha.update (hu t) (sub_ne_zero.mpr ht) hm
  have hg := congrArg natDegree ht
  rw [natDegree_mul (X_sub_C_ne_zero z) h',natDegree_X_sub_C,natDegree_C_mul hj] at hg
  omega

theorem Adapted.correct (h : Adapted a H B) (hn : B.det ≠ 0) :
    ∃ D : PolMat r, Adapted a H D ∧ ∀ z, (evaluate D z).det ≠ 0 := by
  suffices hg : ∀ n : ℕ, ∀ T : PolMat r, T.det.natDegree = n → Adapted a H T → T.det ≠ 0 →
      ∃ D : PolMat r, Adapted a H D ∧ ∀ z, (evaluate D z).det ≠ 0 from hg _ B rfl h hn
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T ht hf hi
    by_cases he : ∀ z, (evaluate T z).det ≠ 0
    · exact ⟨T,hf,he⟩
    push Not at he
    obtain ⟨z,hz⟩ := he
    obtain ⟨D,hD,hd,h'⟩ := hf.decrease hi hz
    exact ih _ (h'.trans_eq ht) D rfl hD hd

end
end ZilberPink.Coordinates.PlaneFlag
