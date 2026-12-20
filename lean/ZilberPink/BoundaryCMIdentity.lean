import ZilberPink.BoundaryCMProductBound

/-!
# Ruling out polynomial identities that force a forbidden coordinate at infinity
-/

namespace ZilberPink.Legendre.RealCM.Boundary

open Function Set Filter
open scoped Topology
noncomputable section

open CuspBalance Coordinates
variable {k : ℕ}

variable {A : Set (Vec k)} {s : Finset (Fin k)} {j : Fin k}
  (v : ℕ → Sample A s j) (hm : Tendsto (fun n => (v n).m) atTop atTop)
  {T : Finset (Fin k × ℂ)} {N : ℕ} {q : Poly k}
include hm in
theorem not_identity (hb : ∀ t ∈ T, IsAlgebraic ℚ t.2) (ha : AvoidsSlices A s T)
    (hq : ∀ i, IsAlgebraic ℚ (q.coeff i))
    (he : ∀ n, (∏ t ∈ T, ((v n).y t.1-t.2))^N = (v n).y j * MvPolynomial.eval (v n).y q) : False := by
  have hv := Small.eval hm (fun n => (v n).σ) (fun n => (v n).y) q hq
    (fun i => Small.bounded hm (fun n => (v n).bounded i))
  have H := hv.mul (small_product v hm hb ha N)
  have hid (n) : (v n).σ (MvPolynomial.eval (v n).y q) *
        (v n).σ (((∏ t ∈ T, ((v n).y t.1-t.2))^N)⁻¹) = modulus (v n).m := by
    rw [←(v n).principal,←map_mul]
    apply congrArg
    have hn : (∏ t ∈ T, ((v n).y t.1-t.2))^N ≠ 0 :=
      pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun t ht => sub_ne_zero.mpr ((ha t ht).2 _ (v n).mem_chart))
    rw [←div_eq_mul_inv,div_eq_iff hn,he n,←mul_assoc]
    simp only [Sample.y,flip,(v n).incident,if_true,comp_apply,
      mul_inv_cancel₀ ((v n).nonzero _ (v n).incident),one_mul]
  simp only [hid] at H
  exact not_small hm H

end
end ZilberPink.Legendre.RealCM.Boundary
