import ZilberPink.JointCuspBranch
import ZilberPink.JointCuspDiagonal
import ZilberPink.JointCuspSize

/-! # The growth tests on a normal crossing polydisk -/

namespace ZilberPink.Coordinates.JointCusp

open HodgeMinors NormedSpace Filter Set
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {N : Fin k → Mat r}

private theorem comparison {x : Vec k × Vec d} (hx : x.1 ∈ PuncturedCube.region k)
    (hm : 1 ≤ ‖logCoord (divisor x)‖) {C D : ℝ} (hc : C ≤ D) (hd : 0 ≤ D) {n m : ℕ} (hn : n ≤ m) :
    C * (1+‖lifts x.1‖)^n ≤ (D * 3^m) * ‖logCoord (divisor x)‖^m := by
  rw [mul_assoc,← mul_pow]
  apply mul_le_mul hc _ (by positivity) hd
  refine (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hn).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  linarith only [hm,norm_lifts hx]

theorem Pencils.endData (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (hk : 0 < k) :
    Relative.EndData w a Q (disk H) (twist N) divisor (1,0) k := by
  have hL : LogPolynomial.Growth (𝓝[≠] (0:ℂ)) id logCoord :=
    logCoord_growth (t := id) nhdsWithin_le_nhds self_mem_nhdsWithin
  have he (t : ℂ) : divisor (t • ((1,0):Vec k × Vec d)) = t^k := by simp [divisor]
  have hd : divisor (0:Vec k × Vec d) = 0 := by simpa only [zero_smul,zero_pow hk.ne'] using he 0
  refine ⟨analytic_divisor _,he,h.ordinary hn,h.branch hn _,?_,?_⟩
  · obtain ⟨C,n,hC⟩ := h.diagonal
    obtain ⟨D,m,hD,ha⟩ := action_bound hn.commute hn.nilp ((formMatrix Q)⁻¹)
    let B := max (C:ℝ) D
    let l := max n m
    have hp : 0 ≤ B := hD.trans (le_max_right ..)
    refine ⟨fun x => (B * 3^l) * ‖logCoord (divisor x)‖^l,?_,
      fun i => Eventually.of_forall fun x hx => continuousAt_divisor_power hx _ _ _⟩
    have ht : Tendsto (divisor : Vec k × Vec d → ℂ) (𝓝 0) (𝓝 0) :=
      hd ▸ (analytic_divisor (0:Vec k × Vec d)).continuousAt.tendsto
    have ht' := ht.eventually (eventually_nhdsWithin_iff.mp (hL.large.eventually (eventually_ge_atTop 1)))
    filter_upwards [ordinary_near,ht'] with x hx ht hn
    obtain ⟨hx,hy,hz⟩ := hx hn
    have hb := hC _ (Metric.ball_subset_closedBall hy) _ hz
    have hh (i : Fin k) : 1 ≤ ‖(-lifts x.1) i‖ := by
      rw [Pi.neg_apply,norm_neg]
      exact (hz i).trans (Complex.im_le_norm _)
    refine ⟨by positivity,fun i => (hb i).trans (comparison hx (ht hn) (le_max_left ..) hp (le_max_left ..)),?_⟩
    intro i j
    have hv := ha _ hh i j
    rw [norm_neg] at hv
    exact hv.trans (comparison hx (ht hn) (le_max_right ..) hp (le_max_right ..))
  obtain ⟨C,n,hC⟩ := (LogPolynomial.Frame.exp_nilpotent (nilpotent_generator hn.commute hn.nilp 1)).polynomial_bound
  refine ⟨logCoord,C,n,hL,?_⟩
  filter_upwards [hL.large.eventually (eventually_ge_atTop 1)] with t ht i j
  have he : lifts (t • (1:Vec k)) = logCoord t • 1 := by ext; simp [lifts]
  rw [twist,Prod.smul_fst,action_inv hn.commute,he,action_smul]
  exact hC.self_of_nhds (logCoord t) ht i j

end
end ZilberPink.Coordinates.JointCusp
