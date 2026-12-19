import ZilberPink.CMSeparateInvariant
import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# Bounds for polynomial relations with singular moduli at infinity

Take the equation as a polynomial in the first coordinate. Its
leading coefficient must dominate the other coefficients in degree
in the second coordinate and have only singular moduli as roots.
Over an exceptional second coordinate off those roots, every first
coordinate is bounded polynomially in the primitive discriminant.
-/

namespace ZilberPink.Legendre

open Polynomial
open scoped NNReal
noncomputable section

private theorem root_le_of_ratios {p : Polynomial ℂ} (hp : p ≠ 0) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i < p.natDegree, ‖p.coeff i / p.leadingCoeff‖ ≤ M)
    {s : ℂ} (hs : p.IsRoot s) : ‖s‖ ≤ M + 1 := by
  let b : ℝ≥0 := ⟨M,hM⟩
  have hn : 0 < ‖p.leadingCoeff‖₊ := nnnorm_pos.mpr (leadingCoeff_ne_zero.mpr hp)
  have hc : p.cauchyBound ≤ b+1 := by
    unfold cauchyBound
    apply add_le_add_left
    apply (div_le_iff₀ hn).mpr
    refine Finset.sup_le fun i hi => (div_le_iff₀ hn).mp ?_
    rw [← nnnorm_div]
    exact h i (Finset.mem_range.mp hi)
  exact (hs.norm_lt_cauchyBound hp).le.trans hc

theorem j_ratio_bound (p q : Polynomial ℂ) (hd : p.natDegree ≤ q.natDegree)
    (hc : ∀ v ∈ q.roots, v ∈ jInvariant '' exceptional) :
    ∃ A : ℝ, 0 < A ∧ ∀ {m : ℕ} {x : ℂ}, x ∈ parameterPoints m →
      ‖p.eval (jInvariant x) / q.eval (jInvariant x)‖ ≤ A * (m:ℝ)^(6*q.natDegree) := by
  refine CM.ratio_bound p q hd (fun hx => parameterPoints_pos hx) ?_
  intro v hv
  obtain ⟨c,hc,rfl⟩ := hc v hv
  exact inverse_j_bound hc

theorem j_relation_bound (P : Polynomial (Polynomial ℂ))
    (hd : ∀ i, (P.coeff i).natDegree ≤ P.leadingCoeff.natDegree)
    (hc : ∀ v ∈ P.leadingCoeff.roots, v ∈ jInvariant '' exceptional) :
    ∃ A : ℝ, 0 < A ∧ ∀ {m : ℕ} {y s : ℂ}, y ∈ parameterPoints m →
      P.leadingCoeff.eval (jInvariant y) ≠ 0 → P.eval₂ (evalRingHom (jInvariant y)) s = 0 →
      ‖s‖ ≤ A * (m:ℝ)^(6*P.leadingCoeff.natDegree) := by
  choose B hB hb using fun i => j_ratio_bound (P.coeff i) P.leadingCoeff (hd i) hc
  let C := ∑ i ∈ Finset.range P.natDegree, B i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => (hB i).le
  refine ⟨C+1,by positivity,fun {m y s} hy hl hs => ?_⟩
  let f := evalRingHom (jInvariant y)
  let p := P.map f
  have he : p.leadingCoeff = P.leadingCoeff.eval (jInvariant y) :=
    leadingCoeff_map_of_leadingCoeff_ne_zero f hl
  have hp : p ≠ 0 := leadingCoeff_ne_zero.mp (he.symm ▸ hl)
  have hs' : p.IsRoot s := by rw [IsRoot.def,eval_map]; exact hs
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from parameterPoints_pos hy)
  let R := (m:ℝ)^(6*P.leadingCoeff.natDegree)
  have hr : 1 ≤ R := one_le_pow₀ hm
  have hu : ∀ i < p.natDegree, ‖p.coeff i / p.leadingCoeff‖ ≤ C*R := by
    intro i hi
    have hi' : i ∈ Finset.range P.natDegree :=
      Finset.mem_range.mpr (hi.trans_le natDegree_map_le)
    have hb' : B i ≤ C := Finset.single_le_sum (fun j _ => (hB j).le) hi'
    rw [he,coeff_map]
    exact (hb i hy).trans (mul_le_mul_of_nonneg_right hb' (zero_le_one.trans hr))
  calc
    _ ≤ C*R + 1 := root_le_of_ratios hp (mul_nonneg hC (zero_le_one.trans hr)) hu hs'
    _ ≤ (C+1)*R := by rw [add_mul,one_mul]; exact add_le_add_right hr _

end
end ZilberPink.Legendre
