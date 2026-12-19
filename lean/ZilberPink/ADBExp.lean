import ZilberPink.ADBWeight

/-!
# The exponentials act trivially modulo two lower weights
-/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Set Matrix WeightEstimate HodgeMinors
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ}
    (E F : GradedEnd w a)

open NormedSpace
open scoped Matrix.Norms.Frobenius

theorem weight_one : (1 : Mat r) ∈ E.weight E 0 := fun _ _ h => by simpa using h

theorem exp_weight {T : Mat r} (ht : T ∈ E.weight E (-2)) (h : IsNilpotent T) :
    exp T - 1 ∈ E.weight E (-2) := by
  obtain ⟨n,hn⟩ := h
  have hp (j) : T^(j+1) ∈ E.weight E (-2) := by
    induction j with
    | zero => simpa using ht
    | succ j ih =>
      rw [pow_succ]
      exact E.mono E (by norm_num) (E.weight_mul E ih ht)
  have he : exp T = ∑ i ∈ Finset.range (n+1), (i.factorial:ℂ)⁻¹ • T^i := by
    rw [exp_eq_tsum ℂ]
    apply tsum_eq_sum
    intro i hi
    rw [pow_eq_zero_of_le (by simp only [Finset.mem_range,not_lt] at hi; omega : n ≤ i) hn,smul_zero]
  rw [he,Finset.sum_range_succ']
  simp only [Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_smul,add_sub_cancel_right]
  exact (E.weight E (-2)).sum_mem (fun j _ => (E.weight E (-2)).smul_mem _ (hp j))

theorem phase_lower (z : ℂ) : phase E.N z - 1 ∈ E.weight E (-2) := by
  apply E.exp_weight ((E.weight E _).smul_mem _ E.n_weight)
  obtain ⟨n,hn⟩ := E.nilp
  exact ⟨n,by rw [smul_pow,hn,smul_zero]⟩

theorem phase_weight (z : ℂ) : phase E.N z ∈ E.weight E 0 := by
  simpa only [sub_add_cancel] using (E.weight E 0).add_mem (E.mono E (by norm_num) (E.phase_lower z)) E.weight_one

def twist (A : Mat r) (z t : ℂ) := phase F.N (-t) * A * phase E.N z

theorem twist_lower {A : Mat r} {k : ℤ} (h : A ∈ E.weight F k) (z t : ℂ) :
    E.twist F A z t - A ∈ E.weight F (k-2) := by
  have hf : phase F.N (-t)*A ∈ E.weight F k := by
    simpa only [add_zero] using E.weight_mul F (F.phase_weight (-t)) h
  have ha := E.weight_mul E hf (E.phase_lower z)
  have hb := E.weight_mul F (F.phase_lower (-t)) h
  rw [show (-2:ℤ)+k = k-2 by omega] at ha
  rw [← sub_eq_add_neg] at hb
  rw [show E.twist F A z t - A = phase F.N (-t)*A*(phase E.N z - 1) + (phase F.N (-t)-1)*A by
    unfold twist
    noncomm_ring]
  exact (E.weight F (k-2)).add_mem ha hb

end
end ZilberPink.Coordinates.SplitLimit.GradedEnd
