import ZilberPink.NodeHeckeNorm
import ZilberPink.NodeHeckeSheet

/-!
# The discriminant norm is a constant algebraic unit

A net zero or pole at the cusp would force the norm or its
reciprocal to vanish identically. Equality of the two orders
therefore follows without counting the triangular indices.
-/

namespace ZilberPink.Legendre.CM.Node

open Function Set Filter
open scoped Topology
noncomputable section

variable {N : ℕ} (hN : 0 < N)

include hN in
private theorem quotient_zero {F G : ℂ → ℂ} {a b : ℂ} {k l : ℕ} (h : l < k)
    (hf : Tendsto (fun z => F z / Q N z ^ k) cusp (𝓝 a))
    (hg : Tendsto (fun z => G z / Q N z ^ l) cusp (𝓝 b)) (hb : b ≠ 0) :
    Tendsto (fun z => F z / G z) cusp (𝓝 0) := by
  have ht := ((Q_limit hN).pow (k-l)).mul (hf.div hg hb)
  rw [zero_pow (by omega : k-l ≠ 0),zero_mul] at ht
  refine ht.congr' (.of_forall fun z => ?_)
  change Q N z ^ (k-l) * ((F z / Q N z ^ k) / (G z / Q N z ^ l)) = F z / G z
  by_cases hn : G z = 0
  · simp [hn]
  have hq := Q_ne N z
  rw [pow_sub₀ _ hq h.le]
  field_simp

include hN in
theorem exists_norm_unit : ∃ c : ℂ, c ≠ 0 ∧ c ∈ O ∧ c⁻¹ ∈ O ∧
    ∀ z : ℂ, 0 < z.im → discNorm N z = c := by
  let a := ∏ A : Rep N, (repSheet hN A).u^2
  let k := ∑ A : Rep N, (repSheet hN A).k*2
  let l := (N*2)*Fintype.card (Rep N)
  let G := fun z => disc z ^ Fintype.card (Rep N)
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun A _ => pow_ne_zero _ (repSheet hN A).ne
  have hi : a ∈ O := O.prod_mem fun A _ => O.pow_mem (repSheet hN A).int _
  have hj : a⁻¹ ∈ O := by
    rw [show a = ∏ A : Rep N, (repSheet hN A).u^2 from rfl,← Finset.prod_inv_distrib]
    exact O.prod_mem fun A _ => by rw [← inv_pow]; exact O.pow_mem (repSheet hN A).inv _
  have hf : Tendsto (fun z => discProd N z / Q N z ^ k) cusp (𝓝 a) := by
    have he := tendsto_finsetProd Finset.univ fun (A : Rep N) _ => (repSheet hN A).disc_limit
    simpa only [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum] using he
  have hg : Tendsto (fun z => G z / Q N z ^ l) cusp (𝓝 1) := by
    have he := (idSheet hN).disc_limit.pow (Fintype.card (Rep N))
    simpa only [idSheet,id_eq,div_pow,one_pow,← pow_mul] using he
  have he : k = l := by
    rcases lt_trichotomy k l with h|h|h
    · have ht : Tendsto (fun z => (discNorm N z)⁻¹) cusp (𝓝 0) := by
        simpa only [discNorm,inv_div] using quotient_zero hN h hg hf ha
      exact (inv_ne_zero (discNorm_ne hN (z:=Complex.I) (by simp))
        ((modular_discNorm_inv hN).constant ht _ (by simp))).elim
    · exact h
    · have ht := quotient_zero hN h hf hg one_ne_zero
      exact (discNorm_ne hN (z:=Complex.I) (by simp) ((modular_discNorm hN).constant ht _ (by simp))).elim
  rw [he] at hf
  have ht := hf.div hg one_ne_zero
  rw [div_one] at ht
  refine ⟨a,ha,hi,hj,(modular_discNorm hN).constant (ht.congr' ?_)⟩
  exact .of_forall fun z => div_div_div_cancel_right₀ (pow_ne_zero _ (Q_ne N z)) _ _

end
end ZilberPink.Legendre.CM.Node
