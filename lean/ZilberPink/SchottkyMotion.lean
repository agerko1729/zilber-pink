import ZilberPink.SchottkyPairs
import ZilberPink.SchottkySecant

/-!
# Uniform secant comparison for holomorphic motions

Scale the derivatives of the moving punctures by an
absolute constant. The resulting secants are consistent
at every point of the punctured plane.
-/

namespace ZilberPink.Energy.Motion

open Function Set Metric

variable {ι : Type*} (p : ι ↪ ℂ)

private def rev (a : Pair ι) : Pair ι := ⟨(a.1.2,a.1.1),a.2.symm⟩

private theorem length_rev (a : Pair ι) : length p (rev a) = length p a := dist_comm _ _

private theorem secant_rev (u : ι → ℂ) (a : Pair ι) : secant p u (rev a) = secant p u a := by
  change (u a.1.2 - u a.1.1) / (p a.1.2 - p a.1.1) = _
  rw [← neg_sub (u a.1.1),← neg_sub (p a.1.1),neg_div_neg_eq]
  rfl

private theorem secant_div (u : ι → ℂ) (a : Pair ι) (c : ℂ) :
    secant p (fun i => u i / c) a = secant p u a / c := by
  unfold secant
  ring

variable [Fintype ι] [Nonempty ι] [DecidableEq ι]

theorem consistent_of_common_endpoint (u : ι → ℂ)
    (hs : ∀ a b : Pair ι, a.1.2 = b.1.2 →
      ‖secant p u a - secant p u b‖ ≤ (1 + |Real.log (length p a) - Real.log (length p b)|) / 20) :
    Consistent p (secant p u) := by
  intro x hx a b
  obtain ⟨c,hca,hcb,hh⟩ := exists_comparable_pair p a b hx
  have ha : ‖secant p u a - secant p u c‖ ≤ (1 + |Real.log (length p a) - Real.log (length p c)|) / 20 := by
    rcases hca with h | h
    · simpa only [secant_rev,length_rev] using hs (rev a) (rev c) h.symm
    · simpa only [secant_rev,length_rev] using hs a (rev c) h.symm
  have hb := hs (rev b) c hcb.symm
  rw [secant_rev,length_rev] at hb
  have ht := dist_triangle (secant p u a) (secant p u c) (secant p u b)
  rw [dist_comm (secant p u c)] at ht
  simp only [dist_eq_norm] at ht
  linarith [hh a (by simp),hh b (by simp),Real.log_nonneg (one_le_penalty p a hx),
    Real.log_nonneg (one_le_penalty p b hx)]

theorem consistent_deriv {f : ℂ → ι → ℂ}
    (hf : ∀ i, DifferentiableOn ℂ (fun t => f t i) (ball 0 1))
    (hi : ∀ t ∈ ball (0:ℂ) 1, Injective (f t)) (hp : ∀ i, f 0 i = p i) :
    Consistent p (secant p (fun i => deriv (fun t => f t i) 0 / 320000)) := by
  apply consistent_of_common_endpoint
  rintro ⟨⟨i,j⟩,hij⟩ ⟨⟨k,l⟩,hkl⟩ he
  change j = l at he
  subst l
  by_cases h : i = k
  · subst k
    simp
  have ht := Schottky.norm_secant_sub_le zero_lt_one (hf i) (hf j) (hf k)
    (fun t h => (hi t h).ne hij) (fun t h => (hi t h).ne hkl) (fun t ht => (hi t ht).ne h)
  simp only [hp,div_one] at ht
  let u := fun i => deriv (fun t => f t i) 0
  let a : Pair ι := ⟨(i,j),hij⟩
  let b : Pair ι := ⟨(k,j),hkl⟩
  change ‖secant p (fun i => u i / 320000) a - secant p (fun i => u i / 320000) b‖ ≤ _
  rw [secant_div,secant_div,← sub_div,norm_div,show ‖(320000:ℂ)‖ = 320000 by norm_num]
  simp only [length,dist_eq_norm]
  change ‖secant p u a - secant p u b‖ ≤ _ at ht
  linarith

end ZilberPink.Energy.Motion
