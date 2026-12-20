import ZilberPink.BKUPathSamples
import ZilberPink.ABNTransport
import ZilberPink.AAQSeparated

/-!
# Generic groups and integral heights in a preselected path marking

From any generic point one can first travel within its subvariety
to a specified intermediate point, then follow the preselected path
to the reference lattice. The multiplicative loss in height is
polynomial in the logarithmic budget of the intermediate point.
-/

namespace ZilberPink.Coordinates.AffinePrincipal

open Set Filter PunctureChain PrimeChart MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {d r : ℕ} {p : Pol d} {hp : p ≠ 0}

open Tensor

variable {V : Variation (obj p hp).M r} {z : (obj p hp).X} {γ : PathChoice z}

theorem ControlledPaths.transported_height (hγ : ControlledPaths V γ) :
    ∃ C N : ℕ, ∀ (y : (obj p hp).X) (R : ℝ), 0 ≤ R → Budget p (back p y).val R →
      ∀ (Z : Subvariety (obj p hp).X) (v : (obj p hp).X),
        y ∈ (Z : Set (obj p hp).X) → v ∈ (Z : Set (obj p hp).X) → V.dimPointLie v = V.data.g Z →
      ∃ δ : Path ((obj p hp).M.point v) ((obj p hp).M.point y),
        range δ ⊆ (obj p hp).M.value ⁻¹' (Z : Set (obj p hp).X) ∧
        pointGroup V.weight V.label (V.transportedFrame (γ y)).val ⊆
          pointGroup V.weight V.label (V.transportedFrame (δ.trans (γ y))).val ∧
        let b := pointBasisHeight V.weight V.label (V.transportedFrame (δ.trans (γ y))).val
        (b : ℝ) ≤ C * (1+R)^N * V.intrinsicHeight Z ∧ V.intrinsicHeight Z ≤ C * b := by
  obtain ⟨A,m,hA,hb⟩ := hγ
  obtain ⟨D,hD⟩ := exists_nat_gt (max 1 A)
  have hd : 1 ≤ D := by exact_mod_cast (le_max_left 1 A).trans hD.le
  have ha : A ≤ D := (le_max_right 1 A).trans hD.le
  obtain ⟨C,N,h⟩ := V.polynomial_transported_height (obj p hp).smooth z
  refine ⟨C*D^N,m*N,fun y R hR he Z v hy hv hg => ?_⟩
  have hr : 1 ≤ (1+R)^m := one_le_pow₀ (by linarith)
  have hu : 1 ≤ (D:ℝ)*(1+R)^m := ((le_max_left 1 A).trans hD.le).trans
    (le_mul_of_one_le_right (by positivity) hr)
  obtain ⟨δ,hδ,hs,h₁,h₂⟩ := h y (γ y) _ hu
    (fun i => (hb y R hR he i).trans (mul_le_mul_of_nonneg_right ha (by positivity))) Z v hy hv hg
  refine ⟨δ,hδ,hs,?_,?_⟩
  · simpa only [Nat.cast_mul,Nat.cast_pow,pow_mul,mul_pow,mul_assoc] using h₁
  exact h₂.trans (Nat.mul_le_mul_right _ (le_mul_of_one_le_right' (one_le_pow₀ hd)))

/-- The intermediate point is chosen before the generic point. -/
theorem ControlledPaths.arithmetic_height (hγ : ControlledPaths V γ) (ha : ArithmeticProjection.Algebraic p) :
    ∃ C N : ℕ, ∀ᶠ k : ℕ in atTop, ∀ Z ∈ (obj p hp).M.chartBounded k, ∃ y ∈ (Z : Set (obj p hp).X),
      ∀ v ∈ (Z : Set (obj p hp).X), V.dimPointLie v = V.data.g Z →
      ∃ δ : Path ((obj p hp).M.point v) ((obj p hp).M.point y),
        range δ ⊆ (obj p hp).M.value ⁻¹' (Z : Set (obj p hp).X) ∧
        pointGroup V.weight V.label (V.transportedFrame (γ y)).val ⊆
          pointGroup V.weight V.label (V.transportedFrame (δ.trans (γ y))).val ∧
        let b := pointBasisHeight V.weight V.label (V.transportedFrame (δ.trans (γ y))).val
        b ≤ k^N * V.intrinsicHeight Z ∧ V.intrinsicHeight Z ≤ C * b := by
  obtain ⟨C,N,h⟩ := hγ.transported_height
  obtain ⟨j,hj⟩ := budget_of_separated (hp := hp) ha
  obtain ⟨s,hs⟩ := (stable p ha hp).exists_separated_tests
  refine ⟨C,s*N+1,?_⟩
  filter_upwards [hs,eventually_ge_atTop j,eventually_ge_atTop (C*2^N),eventually_ge_atTop 1]
    with k hk hjk hC h₁ Z hZ
  obtain ⟨y,hy⟩ := hk Z hZ
  have he : Budget p (back p y).val ((k:ℝ)^s) :=
    hj Z y _ ⟨hy.1,fun i hi q hq => hy.2 i hi q (tests_mono _ hjk hq)⟩
  refine ⟨y,hy.1,fun v hv hg => ?_⟩
  obtain ⟨δ,hδ,hg,hb,hc⟩ := h y _ (by positivity) he Z v hy.1 hv hg
  refine ⟨δ,hδ,hg,?_,hc⟩
  have hi : 1 ≤ k^s := one_le_pow₀ h₁
  have hd : C*(1+k^s)^N ≤ k^(s*N+1) := calc
    _ ≤ C*(2*k^s)^N := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = C*2^N*k^(s*N) := by rw [mul_pow,← pow_mul,mul_assoc]
    _ ≤ _ := by rw [pow_succ,mul_comm (k^(s*N))]; exact Nat.mul_le_mul_right _ hC
  refine le_trans ?_ (Nat.mul_le_mul_right _ hd)
  exact_mod_cast hb


end
end ZilberPink.Coordinates.AffinePrincipal
