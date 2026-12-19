import ZilberPink.KummerEffect
import ZilberPink.KummerResponse

/-!
# A monic Eisenstein approximation from two coprime ones

The extra depth needed to impose the congruence
and obtain a nearby root is explicit.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

variable {m : ℕ} {A δ : ℝ} {t : ℂ} (h : Majorant (m+2) t A)
include h

theorem eval_near {f : Polynomial ℤ} (hf : Bounds A 1 (poly f)) (hd : f.natDegree ≤ m)
    (hr : ∃ z, (poly f).eval z = 0 ∧ ‖t-z‖ ≤ δ) (hb : δ ≤ 1) :
    ‖(poly f).eval t‖ ≤ A^4 * δ := by
  obtain ⟨z,hz,ht⟩ := hr
  exact (hf.near_root h (by rw [degree_poly]; omega) hz (ht.trans hb)).trans
    (mul_le_mul_of_nonneg_left ht (pow_nonneg h.pos.le _))

theorem norm_bound (hd : 0 ≤ δ) :
    (m+2:ℕ)^2 * (A^3*(A^4*δ + A^4*δ)) ≤ A^10*δ := by
  have hm : ((m+2:ℕ):ℝ) ≤ A := by linarith [h.degree]
  have hp := h.pos
  calc
    _ ≤ A^2 * (A^3*(A^4*δ + A^4*δ)) := by gcongr
    _ = 2*(A^9*δ) := by ring
    _ ≤ A*(A^9*δ) := mul_le_mul_of_nonneg_right (by linarith [h.large]) (by positivity)
    _ = _ := by ring

theorem exists_rounded_root {f g : Polynomial ℤ}
    (hc : IsCoprime (realPoly f) (realPoly g)) (hg : g.natDegree ≠ 0)
    (hm : f.natDegree + g.natDegree ≤ m) (hf' : Bounds A 1 (poly f)) (hg' : Bounds A 1 (poly g))
    (hfz : ∃ z, (poly f).eval z = 0 ∧ ‖t-z‖ ≤ δ) (hgz : ∃ z, (poly g).eval z = 0 ∧ ‖t-z‖ ≤ δ)
    {r : ℝ} (hr : 0 < r) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (he : A^10*δ < r^2) :
    ∃ (q : Polynomial ℤ) (z : ℂ), q.natDegree < m+2 ∧
      (perturbed (m+2) q).eval 0 < 0 ∧ size (perturbed (m+2) q) ≤ (m+2:ℕ)+16*Real.log A ∧
        (poly (perturbed (m+2) q)).eval z = 0 ∧ ‖t-z‖ < r := by
  obtain ⟨q,a,b,hq,ha,hb,ha',hb',hp⟩ := exists_perturbation (t:=t) hc hg hm (A^12)
  have h₄ : 4 ≤ A^1 := by linarith [h.large]
  obtain ⟨hp',hB,heval⟩ := rounding_bounds h hf' hg' (fun i => (ha' i).trans h₄) (fun i => (hb' i).trans h₄) ha hb
  obtain ⟨hB,hneg,hsecond,hval⟩ := perturb_effect h hp' hB hp
  let Q := perturbed (m+2) q
  have hqd : Q.natDegree = m+2 := perturbed_degree hq
  have hqn : Q ≠ 0 := (perturbed_monic hq).ne_zero
  have hev : ‖(poly Q).eval t‖ ≤ A^3 * (A^4 * δ + A^4 * δ) := by
    rw [hval]
    refine heval.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg h.pos.le _))
    exact add_le_add (eval_near h hf' (by omega) hfz hd') (eval_near h hg' (by omega) hgz hd')
  have hh : ((poly Q).natDegree:ℝ)^2 * ‖(poly Q).eval t‖ < r^2 * ‖(poly Q).derivative.derivative.eval t‖ := by
    rw [degree_poly,hqd]
    exact ((mul_le_mul_of_nonneg_left hev (sq_nonneg _)).trans (norm_bound h hd)).trans_lt
      (he.trans_le (le_mul_of_one_le_right (sq_nonneg r) hsecond))
  obtain ⟨z,hz,ht⟩ := root_of_second hr.le (poly_ne hqn) hh
  exact ⟨q,z,hq,hneg,size_bound h hqn hqd.le hB,hz,ht⟩

end
end ZilberPink.Precision.LineApprox
