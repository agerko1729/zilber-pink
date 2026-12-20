import ZilberPink.RatioLogScales

/-!
# Quantitative separation for a logarithm divided by an exponential period

The archimedean base is fixed. The coefficient field and the
approximating frequency may vary within the stated degree and
height bounds.
-/

namespace ZilberPink.RatioLog

open Filter Set CauchyJet
open scoped Topology
noncomputable section

variable {K : Type} [Field K] [NumberField K] {α β : K} {k m : ℕ}

theorem quantitative (C : Costs α β k m) (σ : K →+* ℂ) {w γ : ℂ}
    (h : Frequencies w γ (σ α) k m) (hα : Function.Injective (fun s : ℕ => α^s))
    (hd : Module.finrank ℚ K ≤ k) (hm : 3*cost k+4 ≤ m) (hh : 16*m^5 ≤ 2^m) :
    (b (m^12))⁻¹ < ‖σ β-γ‖ := by
  by_contra! hβ
  have hp : 0 < m := by omega
  have ht : m^4 ≤ m^5 := Nat.pow_le_pow_right hp (by decide)
  have hl : m^4 ≤ 2^m := by omega
  have hr : 6*Module.finrank ℚ K*(m^2*(2*m^5)) < m^4*m^4 := by
    refine lt_of_le_of_lt ?_ (surplus hm)
    gcongr
  obtain ⟨c,hc,hc',h₀⟩ := C.auxiliary hl hr
  change ∀ i, |c i| ≤ 2^initial k m at hc'
  have he (s : ℕ) (hs : s ≤ m^4) : ∀ j < s, ∀ r < 2*m^5, table α β c j r = 0 := by
    induction s with
    | zero => simp
    | succ s ih =>
      intro j hj r hr
      by_cases hj' : j < s
      · exact ih (by omega) j hj' r hr
      have hj' : j = s := by omega
      subst j
      by_cases hlt : s < m^2
      · exact h₀ s hlt r hr
      have hS : m^2 ≤ s := le_of_not_gt hlt
      have R := room_of_scales hm hh hS (show s ≤ m^4 by omega)
      have hA : expense (m^4) k m (initial k m) s (m^5) * (Module.finrank ℚ K + 1) ≤ cost k*(s*m^4) := by
        rw [cost,mul_right_comm (24+2*k)]
        exact Nat.mul_le_mul (expense_le (by omega) hS) (by omega)
      exact step C σ R hl hc' hA h hβ (ih (by omega)) r hr
  exact hc (table_injective hα (fun s hs r hr => he (m^4) le_rfl s hs r (by omega)))

end
end ZilberPink.RatioLog
