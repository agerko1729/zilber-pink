import ZilberPink.PointSheetApproximate
import ZilberPink.AAQBase

/-!
# Uniform arithmetic sheets at separated samples

The exponent is independent of the subvariety and its dimension.
The estimate works in every chart where the coordinates of the
sample are bounded by the initial budget.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

def SeparatedSheet (Y : Subvariety X) (k d : ℕ) (x : X) : Prop :=
  M.SeparatedTests Y k d x ∧ ∀ j, M.rep x j ≠ 0 → ‖M.chart j x‖ ≤ k → M.ArithmeticSheet Y j x d

variable {M} [IrreducibleSpace X]

theorem StableOverAlgebraics.exists_separatedSheet (hM : M.StableOverAlgebraics) :
    ∃ c : ℕ, ∀ᶠ k : ℕ in atTop, ∀ Y ∈ M.chartBounded k, ∃ x, M.SeparatedSheet Y k (k^c) x := by
  classical
  by_contra hn
  have he (a : ℕ) : ∃ (k : ℕ) (Y : Subvariety X), a+2 ≤ k ∧ Y ∈ M.chartBounded k ∧
      ¬∃ x, M.SeparatedSheet Y k (k^((a+2)^2)) x := by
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
  have hku : ∀ᶠ a in (L : Filter ℕ), k a ≤ u a := by simpa only [pow_one] using hs 1
  obtain ⟨c,hc⟩ := hM.exists_base_samples
  obtain ⟨b,hb,hb'⟩ := hc L u Y hu (hku.mono fun a ha => M.chartBounded_mono ha (hY a))
  have hj (j : Fin n) : ∀ᶠ a in (L : Filter ℕ),
      M.rep (b a) j ≠ 0 → ‖M.chart j (b a)‖ ≤ k a → M.ArithmeticSheet (Y a) j (b a) (u a ^ ((c+1)*2)) := by
    by_cases ht : ∀ᶠ a in (L : Filter ℕ), M.rep (b a) j ≠ 0 ∧ ‖M.chart j (b a)‖ ≤ k a
    · have hm := hb' j (ht.mono fun _ h => h.1)
      exact (hm.arithmeticSheet hM hu hs (.of_forall hY) (ht.mono fun _ h => h.2)).mono fun _ h _ _ => h
    exact (Ultrafilter.eventually_not.mpr ht).mono fun _ h hj hy => (h ⟨hj,hy⟩).elim
  have h : ∀ᶠ a in (L : Filter ℕ), False := by
    filter_upwards [hku,hb,eventually_all.mpr hj,(eventually_ge_atTop ((c+1)*2)).filter_mono hL] with a ha hb hj h'
    have hk' := hk a
    have hle : u a ^ ((c+1)*2) ≤ k a ^ ((a+2)^2) := by
      unfold u
      rw [← pow_mul,pow_two]
      exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega))
    have hu' := (Nat.pow_le_pow_right (show 0 < u a by omega) (show c ≤ (c+1)*2 by omega)).trans hle
    have hv : (u a:ℝ)^c ≤ (k a ^ ((a+2)^2) : ℕ) := by exact_mod_cast hu'
    apply hn' a
    exact ⟨b a,⟨hb.1,fun j h p hp hn =>
      (Real.exp_le_exp.mpr (neg_le_neg hv)).trans (hb.2 j h p (tests_mono _ ha hp) hn)⟩,
      fun j h hn => (hj j h hn).mono hle⟩
  exact h.exists.choose_spec

end
end ZilberPink.Coordinates.ProjectiveModel
