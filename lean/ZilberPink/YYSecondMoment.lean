import ZilberPink.YYQuadrature

/-!
# Recovering squared distances from the oriented tests

The two probability laws can vary independently. The test differences
need only converge at nonnegative rational thresholds. Uniform quadratic
tail control is imposed along the limiting filter.
-/

namespace ZilberPink.Transport
open Filter Topology
noncomputable section

variable {I : Type*} {l : Filter I} {P Q : I → Law}

def SmallTails (l : Filter I) (P : I → Law) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ᶠ i in l, (P i).quadraticTail L < ε

def TestAgreement (l : Filter I) (P Q : I → Law) : Prop :=
  ∀ (rev : Bool) (z : ℚ), 0 ≤ z →
    Tendsto (fun i => (P i).test rev z - (Q i).test rev z) l (𝓝 0)

theorem TestAgreement.quadrature (h : TestAgreement l P Q) {d : ℚ} (hd : 0 ≤ d) (n : ℕ) :
    Tendsto (fun i => (P i).quadrature d n - (Q i).quadrature d n) l (𝓝 0) := by
  have ht (j : ℕ) (rev : Bool) :
      Tendsto (fun i => (P i).test rev (((j : ℝ)+1)*d) -
        (Q i).test rev (((j : ℝ)+1)*d)) l (𝓝 0) := by
    simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] using
      h rev (((j : ℚ)+1)*d) (by positivity)
  have H := (tendsto_finsetSum (Finset.range n)
    (fun j _ => (ht j false).add (ht j true))).const_mul (2 * (d : ℝ))
  simp only [zero_add, Finset.sum_const_zero, mul_zero] at H
  refine H.congr' (Eventually.of_forall fun i => ?_)
  dsimp only [Law.quadrature]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem TestAgreement.second (h : TestAgreement l P Q)
    (hP : SmallTails l P) (hQ : SmallTails l Q) :
    Tendsto (fun i => (P i).second - (Q i).second) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨a, ha⟩ := hP (ε/3) (by positivity)
  obtain ⟨b, hb⟩ := hQ (ε/3) (by positivity)
  let L := max a b
  obtain ⟨m, hm⟩ := exists_nat_gt ((L : ℝ) / (ε/3))
  have hm' : (0 : ℝ) < m := (by positivity : (0 : ℝ) ≤ L / (ε/3)).trans_lt hm
  let d : ℚ := (m : ℚ)⁻¹
  let n := L*m
  have hd : 0 ≤ d := by positivity
  have hd' : 0 ≤ (d : ℝ) := by exact_mod_cast hd
  have he : (n : ℝ) * d = L := by
    simp [n, d, hm'.ne']
  have he' : (n : ℝ) * (d : ℝ)^2 < ε/3 := by
    rw [pow_two, ← mul_assoc, he]
    simp only [d, Rat.cast_inv, Rat.cast_natCast, ← div_eq_mul_inv]
    apply (div_lt_iff₀ hm').mpr
    simpa only [mul_comm] using (div_lt_iff₀ (by positivity : 0 < ε/3)).mp hm
  have H := Metric.tendsto_nhds.mp (h.quadrature hd n) (ε/3) (by positivity)
  filter_upwards [ha, hb, H] with i h₁ h₂ h₃
  obtain ⟨hlP, huP⟩ := (P i).quadrature_bounds hd' n
  obtain ⟨hlQ, huQ⟩ := (Q i).quadrature_bounds hd' n
  rw [he] at huP huQ
  have htP := ((P i).quadraticTail_anti (Nat.cast_le.mpr (le_max_left a b))).trans_lt h₁
  have htQ := ((Q i).quadraticTail_anti (Nat.cast_le.mpr (le_max_right a b))).trans_lt h₂
  rw [Real.dist_eq, sub_zero, abs_lt] at h₃ ⊢
  constructor <;> linarith only [hlP, huP, hlQ, huQ, htP, htQ, h₃.1, h₃.2, he']

end
end ZilberPink.Transport
