import ZilberPink.RelativePositiveDrop
import Mathlib.Probability.CDF

/-!
# A relative law is uniquely determined by its forward tail integrals
-/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

open ProbabilityTheory

private theorem complementary (P : Law) (x : ℝ) : P.μ.real (Ioi x) = 1-cdf P.μ x := by
  rw [cdf_eq_real,← compl_Iic,measureReal_compl measurableSet_Iic]
  simp

theorem ext_measure {P Q : Law} (he : P.μ = Q.μ) : P = Q := by
  cases P
  cases Q
  cases he
  rfl

theorem ext_test {P Q : Law} (h : ∀ s, P.test false s = Q.test false s) : P = Q := by
  have le_cdf (A B : Law) (he : ∀ s, A.test false s = B.test false s) (s : ℝ) :
      cdf B.μ s ≤ cdf A.μ s := by
    have ht := ((cdf A.μ).right_continuous s).mono Ioi_subset_Ici_self
    apply ge_of_tendsto ht
    filter_upwards [eventually_mem_nhdsWithin] with t ht'
    have hh : s < t := ht'
    have h₁ := (A.test_drop hh.le).1
    have h₂ := (B.test_drop hh.le).2
    rw [he,he] at h₁
    have hu := le_of_mul_le_mul_right (h₁.trans h₂) (sub_pos.mpr hh)
    rw [complementary,complementary] at hu
    linarith only [hu]
  have hc : cdf P.μ = cdf Q.μ := by
    ext x
    exact (le_cdf Q P (fun s => (h s).symm) x).antisymm (le_cdf P Q h x)
  apply ext_measure
  rw [← measure_cdf P.μ,← measure_cdf Q.μ,hc]

end
end ZilberPink.Transport.Law
