import ZilberPink.CollisionBranch
import ZilberPink.CollisionNorm
import ZilberPink.CollisionSlow

/-!
# Growth tests for a family of punctured lines

One bound controls the Weil diagonal and the untwisting
in a neighborhood. Only the central line requires a
bound for the inverse untwisting.
-/

namespace ZilberPink.Coordinates.HodgeMinors.Relative

open Filter Set Matrix WeightedDisk
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r k : ℕ}
    {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H U : E → Mat r} {e : Rows r k}
    {g : E → ℂ} {b : E} {n : ℕ}

structure EndData (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (H U : E → Mat r)
    (g : E → ℂ) (b : E) (n : ℕ) : Prop where
  divisor : AnalyticAt ℂ g 0
  axis : ∀ t : ℂ, g (t • b) = t^n
  regular : ∀ᶠ x in 𝓝 (0:E), g x ≠ 0 → Polarized w a Q (H x) ∧ (U x).det ≠ 0 ∧ JointBranch w a Q H U x
  branch : ∀ᶠ v in 𝓝 (0:E × ℂ), g (v.1 + v.2 • b) ≠ 0 →
    HasBranch w a Q (fun t => H (v.1 + t • b)) (fun t => U (v.1 + t • b)) v.2
  moderate : ∃ A : E → ℝ, (∀ᶠ x in 𝓝 (0:E), g x ≠ 0 → 0 ≤ A x ∧
      (∀ i, (weilForm w a Q (H x) i i).re ≤ A x) ∧ (∀ i j, ‖(U x * (formMatrix Q)⁻¹) i j‖ ≤ A x)) ∧
    ∀ m : ℕ, ∀ᶠ x in 𝓝 (0:E), g x = 0 → ContinuousAt (fun y => A y^m * ‖g y‖) x
  inverse : ∃ (z : ℂ → ℂ) (C : ℝ) (m : ℕ), LogPolynomial.Growth (𝓝[≠] (0:ℂ)) id z ∧
    ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ i j, ‖(U (t • b))⁻¹ i j‖ ≤ C * ‖z t‖^m

def minor (e : Rows r k) (H U : E → Mat r) := fun x => wedge e (U x * H x)

def denominator (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (e : Rows r k) (H : E → Mat r) :=
  fun x => value w Q (level a e) (wedge e (H x))

theorem EndData.slow (h : EndData w a Q H U g b n) (he : Select a p e) :
    Slow (minor e H U) (denominator w a Q e H) b n := by
  letI : Nonempty (Rows r k) := ⟨e⟩
  obtain ⟨z,C,m,hz,hC⟩ := h.inverse
  obtain ⟨A,hA,ha⟩ := exists_value_bound w Q (level a e) k
  let M := (Fintype.card (Rows r k):ℝ)
  have ht : Tendsto (fun t : ℂ => t • b) (𝓝[≠] 0) (𝓝 0) := by
    have ho : ContinuousAt (fun t : ℂ => t • b) 0 := continuousAt_id.smul continuousAt_const
    simpa only [zero_smul] using ho.tendsto.mono_left nhdsWithin_le_nhds
  apply slow_of_log_bound n hz (C := A * (M*|C|^k)^2) (m := (m*k)*2)
  filter_upwards [ht.eventually h.regular,hC,self_mem_nhdsWithin] with t ht hc hn
  obtain ⟨ht,hd,_⟩ := ht (by rw [h.axis]; exact pow_ne_zero _ hn)
  refine ⟨he.wedge_pos ht,(ha _).trans ?_⟩
  have hb := inverse_wedge_bound (B := H (t • b)) e hd (show 0 ≤ |C| * ‖z t‖^m by positivity)
    (fun i j => (hc i j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) hA).trans_eq ?_
  unfold minor M
  rw [pow_mul ‖z t‖,pow_mul ‖z t‖,mul_pow |C|]
  ring

end
end ZilberPink.Coordinates.HodgeMinors.Relative
