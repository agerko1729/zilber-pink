import ZilberPink.CauchySpotValue

/-!
# Polynomial growth in a bounded exterior chart
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

namespace CauchySystem

open Energy MeasureTheory
open scoped ContDiff

variable {ι : Type} [Fintype ι] {C : Coeff plane ι} (T : Current C)
  {x : ℂ} {f g : Test plane ι}

open WeightedPlane

def disk (x : ℂ) : Spot plane x := ⟨plane.chart x,plane.mem x,1,zero_lt_one,subset_univ _⟩

theorem disk_bound (n : ℕ) (hx : 1 ≤ ‖x‖) {f : Scalar} {M : ℝ} (hm : 0 ≤ M)
    (hs : support f.val ⊆ (disk x).set) (hb : ∀ z ∈ (disk x).set, ‖f.val z‖ ≤ M) :
    ‖lift n f‖ ≤ (5*‖x‖^2)^n*M*(1+Real.pi) := by
  have he : plane.area.real (disk x).set = Real.pi := by rw [Spot.area];simp [disk]
  rw [← he]
  apply norm_lp_le (times (field_h n) f) (disk x).compact (fun _ hz => hs (right_ne_zero_of_mul hz)) (by positivity)
  intro z hz
  have hd : ‖z-x‖ ≤ 1 := (disk x).dist_le hz
  have hr : ‖z‖ ≤ 2*‖x‖ := by linarith only [norm_sub_norm_le z x,hd,hx]
  have hh : h z ≤ 5*‖x‖^2 := by
    unfold h
    nlinarith only [hx,mul_self_le_mul_self (norm_nonneg z) hr]
  change ‖(h z : ℂ)^n * f.val z‖ ≤ _
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (h_pos z)]
  exact mul_le_mul (pow_le_pow_left₀ (h_pos z).le hh _) (hb z hz) (norm_nonneg _) (by positivity)

theorem Current.growth : ∃ (d : ℕ) (C' : ℝ), 0 ≤ C' ∧ ∀ (x : ℂ) (u : Fields ι),
    1 ≤ ‖x‖ → (∀ᶠ z in 𝓝 x, Solves C u z) →
    (∀ z ∈ (disk x).set, Solves C u z ∧ ∀ i, ‖u i z‖ ≤ 1) →
    ‖T.value u x‖ ≤ C'*‖x‖^d := by
  obtain ⟨n,c,hc,ht⟩ := T.bound
  obtain ⟨M,hM,hm⟩ := cut_bound
  refine ⟨2*n,c*5^n*(2*M)*(1+Real.pi),by positivity,fun x u hx hu h => ?_⟩
  let B := disk x
  let f := localized B (fun z hz => (h z hz).1)
  have hf : Represents f u x := localized_rep B _
  have hd : Clear (op C f) x := hf.clear hu
  let k := kernelTest C f x hd
  have he (i z) : (k i).val z = B.test z * u i z := localized_kernel ..
  have hk : ‖lifts (lift n) k‖ ≤ (5*‖x‖^2)^n*(2*M)*(1+Real.pi) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => disk_bound n hx (by positivity) ?_ ?_
    · intro z hz
      change (k i).val z ≠ 0 at hz
      rw [he] at hz
      exact B.supported_test (subset_closure (left_ne_zero_of_mul hz))
    intro z hz
    rw [he,norm_mul]
    have hv := B.test_bound hM hm z
    change ‖B.test z‖ ≤ 2 * (1^2)⁻¹ * M at hv
    exact (mul_le_of_le_one_right (norm_nonneg _) ((h z hz).2 i)).trans (by simpa using hv)

  rw [T.value_of_rep hu hf,T.value_eq hd (coordinate_kernel C f x hd)]
  refine ((ht k).trans (mul_le_mul_of_nonneg_left hk hc)).trans_eq ?_
  rw [mul_pow,pow_mul]
  ring

end CauchySystem
end
end ZilberPink.RiemannCover
