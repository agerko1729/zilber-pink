import ZilberPink.AAQChart
import ZilberPink.AAQGeneric

/-!
# A uniform power in the separation exponent

If no single power suffices, choose counterexamples whose
budgets tend to infinity. An intermediate scale dominates
each fixed power of the budget. Every fixed power of the
intermediate scale still fits inside the failed exponent.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

theorem uniform_exponent
    (h : ∀ (L : Ultrafilter ℕ) (u k : ℕ → ℕ) (Z : ℕ → Subvariety X),
      Tendsto u (L : Filter ℕ) atTop → Subpower L k u →
      (∀ a, Z a ∈ M.chartBounded (k a)) →
      ∃ C : ℕ, ∀ᶠ a in (L : Filter ℕ), ∃ x, M.SeparatedTests (Z a) (k a) (((k a : ℝ)+1)*(u a : ℝ)^C) x) :
    ∃ c : ℕ, ∀ᶠ k : ℕ in atTop, ∀ Y ∈ M.chartBounded k, ∃ x, M.SeparatedTests Y k ((k : ℝ)^c) x := by
  classical
  by_contra hn
  have he (a : ℕ) : ∃ (k : ℕ) (Y : Subvariety X), a+2 ≤ k ∧ Y ∈ M.chartBounded k ∧
      ¬∃ x, M.SeparatedTests Y k ((k : ℝ)^((a+2)^2)) x := by
    have hv := not_eventually.mp (not_exists.mp hn ((a+2)^2))
    obtain ⟨k,hk,ha⟩ := (hv.and_eventually (eventually_ge_atTop (a+2))).exists
    obtain ⟨Y,hh⟩ := not_forall.mp hk
    exact ⟨k,Y,ha,Classical.not_imp.mp hh⟩
  choose k Y hk hY hn' using he
  let L : Ultrafilter ℕ := Ultrafilter.of atTop
  have hL : (L : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let u := fun a => k a ^ (a+2)
  have hs : Subpower L k u := by
    intro d
    filter_upwards [(eventually_ge_atTop d).filter_mono hL] with a ha
    have h₁ := hk a
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hu : Tendsto u (L : Filter ℕ) atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [(eventually_ge_atTop b).filter_mono hL,hs 1] with a ha hb
    rw [pow_one] at hb
    exact ha.trans ((Nat.le_add_right a 2).trans ((hk a).trans hb))
  obtain ⟨C,hC⟩ := h L u k Y hu hs hY
  obtain ⟨a,⟨x,hx,hp⟩,ha⟩ := (hC.and ((eventually_ge_atTop C).filter_mono hL)).exists
  have hka : (2 : ℝ) ≤ k a := by exact_mod_cast (show 2 ≤ k a from (Nat.le_add_left 2 a).trans (hk a))
  have hd : 2 + (a+2)*C ≤ (a+2)^2 := by nlinarith [Nat.mul_le_mul_left (a+2) ha]
  have heq : ((k a : ℝ)+1)*(u a : ℝ)^C ≤ (k a : ℝ)^((a+2)^2) := by
    calc
      _ ≤ (k a : ℝ)^2 * (u a : ℝ)^C := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = (k a : ℝ)^(2+(a+2)*C) := by simp only [u,Nat.cast_mul,Nat.cast_pow,pow_add,pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hd
  exact hn' a ⟨x,hx,fun j hj p hm hh =>
    (Real.exp_le_exp.mpr (neg_le_neg heq)).trans (hp j hj p hm hh)⟩

end
end ZilberPink.Coordinates.ProjectiveModel
