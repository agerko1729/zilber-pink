import ZilberPink.DiskObstructionReduction
import ZilberPink.LineApproxTest

/-!
# Arithmetic tests for the low degrees in the induction
-/

namespace ZilberPink.Precision.DiskObstruction

open Polynomial
noncomputable section

open Filter Coordinates
open scoped Topology
variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g r : ℝ} {x : ℕ → Vec n}

theorem integral_test {p : ZPoly n} (hp : p ≠ 0) {i : ℕ} (hi : 0 < i)
    (hd : p.totalDegree ≤ i) (hg : 2*height p ≤ i) : cast n p ∈ tests (Fin n) i := by
  let f := MvPolynomial.map (Int.castRingHom ℚ) p
  have hc (e : Fin n →₀ ℕ) : f.coeff e = ((p.coeff e:ℤ):ℚ) := by
    unfold f
    rw [MvPolynomial.coeff_map]
    rfl
  have he : f.totalDegree = p.totalDegree := by
    unfold f MvPolynomial.totalDegree
    rw [MvPolynomial.support_map_of_injective _ (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective)]
  refine ⟨ℚ,inferInstance,inferInstance,algebraMap ℚ ℂ,f,by simpa using hi,he.le.trans hd,?_,?_⟩
  · intro e
    rw [hc,logHeight_intCast,Module.finrank_self,Nat.cast_one,mul_one]
    have hb := coeff_le_size (cast n p) e
    rw [cast_coeff] at hb
    have hh := Real.log_le_log (show 0 < max ‖((p.coeff e:ℤ):ℂ)‖ 1 by positivity) (max_le hb (one_le_size hp))
    change _ ≤ height p at hh
    nlinarith only [hh,hg,Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) i]
  · ext e
    simp only [MvPolynomial.coeff_map,hc,map_intCast,cast_coeff]

theorem low_degrees (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x) (hr : g < r) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ a in (L : Filter ℕ), ∀ A : ℝ, 128 ≤ A → (A^8)^m ≤ u a →
      ∀ (f : ZPoly n), f ≠ 0 → (f.totalDegree:ℝ) ≤ A^3 → height f ≤ A^7 →
        ∀ H, loss f (x a) H ≤ (u a:ℝ)^r := by
  obtain ⟨m,hm,h⟩ := hi.power_separation hu hm hr hr
  refine ⟨m,hm,?_⟩
  filter_upwards [h] with a ha A hA hu f hf hd hg H
  let i := ⌈2*A^7⌉₊
  have h₀ := Nat.le_ceil (2*A^7)
  have hp : 0 < i := Nat.ceil_pos.mpr (by positivity)
  have h₁ : 1 ≤ A := by linarith
  have h₂ : (i:ℝ) ≤ A^8 := calc
    _ ≤ 2*A^7+1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ 3*A^7 := by linarith [one_le_pow₀ (n:=7) h₁]
    _ ≤ A*A^7 := by gcongr; linarith
    _ = _ := by ring
  have hu' : i^m ≤ u a := by
    exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg i) h₂ m).trans hu
  have h₃ : f.totalDegree ≤ i := Nat.cast_le.mp (hd.trans
    ((pow_le_pow_right₀ h₁ (show 3 ≤ 7 by omega)).trans (by linarith [one_le_pow₀ (n:=7) h₁])))
  have he := integral_test hf hp h₃ (by linarith)
  obtain ⟨e,hn⟩ : ∃ e, f.coeff e ≠ 0 := by
    by_contra! h
    exact hf (by ext e; simp [h])
  have ht := ha i hu' _ he (mt cast_eq_zero.mp hf) (x a) (Metric.mem_ball_self (Real.exp_pos _)) e
  rw [cast_coeff] at ht
  have h₄ := (le_mul_of_one_le_right (Real.exp_nonneg _) (LineApprox.int_norm hn)).trans ht.le
  have h₅ := h₄.trans (le_size _ (t:=x a) (Real.exp_nonneg (-H)) (fun i => by simp [Real.exp_nonneg]))
  have h₆ := Real.log_le_log (Real.exp_pos _) h₅
  rw [Real.log_exp] at h₆
  unfold loss
  linarith

end
end ZilberPink.Precision.DiskObstruction
