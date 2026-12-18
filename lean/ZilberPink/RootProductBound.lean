import Mathlib.Analysis.Polynomial.CauchyBound
import ZilberPink.RootProduct

namespace ZilberPink.PrimeChart

open Coordinates
open scoped NNReal

variable {d : ℕ} {f : Polynomial (Pol d)}

private theorem eval_bound (p : Pol d) :
    ∃ (C : ℝ≥0) (m : ℕ), ∀ t : Vec d, ‖MvPolynomial.eval t p‖₊ ≤ C * (1 + ‖t‖₊) ^ m := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨‖c‖₊, 0, fun _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨b, m, hb⟩ := hp
    obtain ⟨c, n, hc⟩ := hq
    refine ⟨b + c, max m n, fun t => ?_⟩
    rw [map_add, add_mul]
    have h : 1 ≤ 1 + ‖t‖₊ := le_self_add
    exact (nnnorm_add_le _ _).trans (add_le_add
      ((hb t).trans (mul_le_mul' le_rfl (pow_le_pow_right₀ h (le_max_left _ _))))
      ((hc t).trans (mul_le_mul' le_rfl (pow_le_pow_right₀ h (le_max_right _ _)))))
  | mul_X p i hp =>
    obtain ⟨b, m, hb⟩ := hp
    refine ⟨b, m + 1, fun t => ?_⟩
    rw [map_mul, MvPolynomial.eval_X, nnnorm_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul' (hb t) ((nnnorm_le_pi_nnnorm t i).trans le_add_self)

/-- Cauchy's bound is uniform in the roots and grows at most polynomially
with the base point. -/
theorem specialized_roots_bound (hm : f.Monic) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (t : Vec d) (z : ℂ),
      f.eval₂ (MvPolynomial.eval t) z = 0 → ‖z‖ ≤ C * (1 + ‖t‖) ^ m := by
  choose b n hb using fun i : ℕ => eval_bound (f.coeff i)
  let S := Finset.range f.natDegree
  let C := S.sup b
  let m := S.sup n
  refine ⟨(C + 1 : ℝ≥0), by positivity, m, fun t z hz => ?_⟩
  let p := f.map (MvPolynomial.eval t)
  have hp : p.Monic := hm.map _
  have hd : p.natDegree = f.natDegree := hm.natDegree_map _
  have hr : p.IsRoot z := by rwa [Polynomial.eval₂_eq_eval_map] at hz
  have hh : p.cauchyBound ≤ (C + 1) * (1 + ‖t‖₊) ^ m := by
    rw [Polynomial.cauchyBound, hd, hp.leadingCoeff, nnnorm_one, div_one, add_mul, one_mul]
    have h : 1 ≤ 1 + ‖t‖₊ := le_self_add
    refine add_le_add (Finset.sup_le fun i hi => ?_) (one_le_pow₀ h)
    simp only [p, Polynomial.coeff_map]
    exact (hb i t).trans (mul_le_mul' (Finset.le_sup hi) (pow_le_pow_right₀ h (Finset.le_sup hi)))
  exact (hr.norm_lt_cauchyBound hp.ne_zero).le.trans hh

/-- Products over any selection of distinct roots have polynomial growth.
No continuity of the selection is required. -/
theorem rootProduct_bound {L : Vec d → Finset ℂ} (hm : f.Monic)
    (hr : ∀ t z, z ∈ L t → f.eval₂ (MvPolynomial.eval t) z = 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ v : Vec (d + 1),
      ‖rootProduct L v‖ ≤ C * (1 + ‖v‖) ^ m := by
  obtain ⟨C, hC, m, hb⟩ := specialized_roots_bound hm
  refine ⟨(1 + C) ^ f.natDegree, by positivity, (m + 1) * f.natDegree, fun v => ?_⟩
  let t := Fin.tail v
  let R := 1 + ‖v‖
  have ht : ‖t‖ ≤ ‖v‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm v i.succ
  have hR : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  let D := (1 + C) * R ^ (m + 1)
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hC.le) (one_le_pow₀ hR)
  have hcard : (L t).card ≤ f.natDegree := by
    rw [← hm.natDegree_map (MvPolynomial.eval t)]
    apply Polynomial.card_le_degree_of_subset_roots
    intro z hz
    apply (Polynomial.mem_roots (hm.map _).ne_zero).mpr
    simpa only [Polynomial.IsRoot, Polynomial.eval₂_eq_eval_map] using hr t z hz
  have hfac (z : ℂ) (hz : z ∈ L t) : ‖v 0 - z‖ ≤ D := by
    have hz' := hb t z (hr t z hz)
    have hx : ‖v 0‖ ≤ R := (norm_le_pi_norm v 0).trans (le_add_of_nonneg_left zero_le_one)
    have ha : R ≤ R ^ (m + 1) := by
      simpa only [pow_one] using pow_le_pow_right₀ hR (show 1 ≤ m + 1 from Nat.succ_pos m)
    have he : (1 + ‖t‖) ^ m ≤ R ^ (m + 1) :=
      (pow_le_pow_left₀ (by positivity) (add_le_add_right ht 1) m).trans
        (pow_le_pow_right₀ hR (Nat.le_succ m))
    rw [show D = R ^ (m + 1) + C * R ^ (m + 1) by simp [D, add_mul]]
    exact (norm_sub_le _ _).trans (add_le_add (hx.trans ha)
      (hz'.trans (mul_le_mul_of_nonneg_left he hC.le)))
  calc
    _ ≤ ∏ z ∈ L t, ‖v 0 - z‖ := Finset.norm_prod_le _ _
    _ ≤ ∏ _z ∈ L t, D := Finset.prod_le_prod (fun _ _ => norm_nonneg _) hfac
    _ = D ^ (L t).card := Finset.prod_const _
    _ ≤ D ^ f.natDegree := pow_le_pow_right₀ hD hcard
    _ = _ := by rw [pow_mul, ← mul_pow]

end ZilberPink.PrimeChart
