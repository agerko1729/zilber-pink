import ZilberPink.CuspFaceEquation
import ZilberPink.CuspFaceUpper
import ZilberPink.CuspFaceRoots
import ZilberPink.CuspGeneralLower

/-!
# Lower bounds for the polynomial of the leading face
-/

namespace ZilberPink.Legendre.CuspFace

open Filter Set Polynomial AtInfinity
open scoped Topology
noncomputable section

open CuspBranches CuspBalance RatioLog

theorem Algebraic.face_root {P : Bivar} (hp : Algebraic P) (a : ℕ × ℕ) {c : ℂ} (hc : c ∈ (face P a).roots) :
    IsAlgebraic ℚ c := by
  let v (i : ℕ × ℕ) : algebraicClosure ℚ ℂ := ⟨coeff P i,mem_algebraicClosure_iff.mpr (hp i)⟩
  let q := ∑ i ∈ highest P a, monomial i.2 (v i)
  have he : q.map (algebraMap (algebraicClosure ℚ ℂ) ℂ) = face P a := by
    unfold q face
    rw [Polynomial.map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_monomial]; rfl
  have hn : q ≠ 0 := by intro h; simp [← he,h] at hc
  have h : IsAlgebraic (algebraicClosure ℚ ℂ) c := by
    refine ⟨q,hn,?_⟩
    rw [aeval_def,eval₂_eq_eval_map,he]
    exact isRoot_of_mem_roots hc
  have : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgebraic ℚ ℂ
  exact (show IsIntegral ℚ c from isIntegral_trans c h.isIntegral).isAlgebraic

private theorem product_gap (R : ℝ) {a : ℕ × ℕ} (hd : 0 < a.1) (he : 0 < a.2) (s : Multiset ℂ)
    (hs : ∀ c ∈ s, IsAlgebraic ℚ c) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ v, Balanced R a n v →
      1 ≤ A*rate n^s.card*‖(s.map (v-·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @cons c s ih =>
    obtain ⟨B,hB,hb⟩ := root_gap R hd he (hs c (by simp))
    obtain ⟨D,hD,hg⟩ := ih (fun w hw => hs w (Multiset.mem_cons_of_mem hw))
    refine ⟨B*D,mul_pos hB hD,?_⟩
    filter_upwards [hb,hg] with n hb hg v hv
    rw [Multiset.card_cons,pow_succ,Multiset.map_cons,Multiset.prod_cons,norm_mul]
    exact (one_le_mul_of_one_le_of_one_le (hb v hv) (hg v hv)).trans_eq (by ring)

theorem lower (R : ℝ) {P : Bivar} (hP : P ≠ 0) (hp : Algebraic P) {a : ℕ × ℕ} (ha : a ∈ slopes P) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ v, Balanced R a n v →
      1 ≤ A*rate n^(face P a).natDegree*‖(face P a).eval v‖ := by
  let q := face P a
  obtain ⟨hd,he⟩ := slopes_pos ha
  obtain ⟨B,hB,h⟩ := product_gap R hd he q.roots (fun _ hc => hp.face_root a hc)
  have hq : 0 < ‖q.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr (face_ne hP he))
  refine ⟨B/‖q.leadingCoeff‖,div_pos hB hq,?_⟩
  filter_upwards [h] with n hn v hv
  change 1 ≤ _ * rate n ^ q.natDegree * ‖q.eval v‖
  rw [(IsAlgClosed.splits q).eval_eq_prod_roots,(IsAlgClosed.splits q).natDegree_eq_card_roots,norm_mul]
  exact (hn v hv).trans_eq (by field_simp)

theorem excludes (R : ℝ) {P : Bivar} (hP : P ≠ 0) (hp : Algebraic P) {a : ℕ × ℕ} (ha : a ∈ slopes P) :
    ∀ᶠ n : ℕ in atTop, ∀ t v, Annulus R t v → Balanced R a n v → t^a.2 = modulus n →
      value P (t^a.2) (v*t^a.1) ≠ 0 := by
  obtain ⟨B,hB,hb⟩ := lower R hP hp ha
  obtain ⟨D,hD,hg⟩ := upper P a R
  let k := (face P a).natDegree
  filter_upwards [hb,CuspGeneral.principal_gain ((B*D)^a.2) (k*a.2)] with n hb hn t v hv ht he hz
  have hr := rate_pos n
  have hm : ‖t‖ ≤ B*D*rate n^k := calc
    _ ≤ ‖t‖ * (B*rate n^k*‖(face P a).eval v‖) := le_mul_of_one_le_right (norm_nonneg _) (hb v ht)
    _ = B*rate n^k * (‖t‖*‖(face P a).eval v‖) := by ring
    _ ≤ B*rate n^k * D := mul_le_mul_of_nonneg_left (hg t v hv hz) (by positivity)
    _ = _ := by ring
  rw [← he,norm_pow,pow_mul,← mul_pow] at hn
  exact hn.not_ge (pow_le_pow_left₀ (norm_nonneg _) hm _)

end
end ZilberPink.Legendre.CuspFace
