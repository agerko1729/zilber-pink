import ZilberPink.BKUPathAngle
import ZilberPink.BKUPathGaps

/-!
# Polynomial cost in the logarithmic distance from the endpoints

There is no lower bound on the distance between two different
punctures. Only their number and distances to 0 and 1 matter.
-/

namespace ZilberPink.Coordinates.PunctureChain

open Filter Set Metric
open scoped Topology
noncomputable section

theorem exists_cost (n : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ (P : Finset ℂ) (R : ℝ), P.card ≤ n → 0 ≤ R →
      (∀ z ∈ P, ∀ b : Bool, Real.exp (-R) ≤ ‖z-endpoint b‖) →
      ∀ D : Cost ℂ, D.Disks P s → D.move 0 1 (C*(1+R)^N) := by
  obtain ⟨η,W,hη,hW,hv⟩ := exists_vertex n
  have he : 1 < 1+s*(min η 1)/2 := lt_add_of_pos_right 1 (by positivity)
  obtain ⟨N,hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt he).eventually (eventually_ge_atTop 2)).exists
  let H := Real.log (W/s)
  have hH : 0 ≤ H := Real.log_nonneg ((le_div_iff₀ hs).mpr (by linarith))
  have hW' : 0 < W := zero_lt_one.trans_le hW
  have hex : Real.exp (-H)*W = s := by
    rw [Real.exp_neg,show Real.exp H = W/s from Real.exp_log (div_pos hW' hs)]
    field_simp
  let K := 2*2^n
  let A := 2*(2*(1+H)^N)^K
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A^2,N*K*2,by positivity,fun P R hn hr hp D hd => ?_⟩
  obtain ⟨v,hv⟩ := hv P hn
  let t := -(R+H)
  have ht : t ≤ 0 := by unfold t; linarith
  have hb (b : Bool) : D.move (endpoint b) v (A*(1+R)^(N*K)) := by
    let a := endpoint b
    let w := v-a
    obtain ⟨hw,hw',hang⟩ := hv b
    have hgap : ∀ z ∈ ball a (Real.exp (-R)), AnalyticAt ℂ id z ∧ id z ∉ P := by
      intro z hz
      exact ⟨analyticAt_id,fun hm => (hp z hm b).not_gt (show ‖z-a‖ < Real.exp (-R) by simpa only [mem_ball,dist_eq_norm] using hz)⟩
    have hdist : ‖ray a w t - a‖ ≤ s * Real.exp (-R) := by
      rw [ray,add_sub_cancel_left,norm_mul,Complex.norm_exp,Complex.ofReal_re]
      calc
        _ ≤ Real.exp t * W := mul_le_mul_of_nonneg_left hw' (Real.exp_pos _).le
        _ = _ := by rw [show t = -R + -H by unfold t; ring,Real.exp_add,mul_assoc,hex,mul_comm]
    have h₀ := hd.move (Real.exp_pos _) id hgap hdist
    have h₁ := hd.ray hs hη hN (sub_ne_zero.mpr hw) hang ht
    have h₂ : ray a w (0:ℝ) = v := by simp [ray,w]
    change D.move (ray a w t) (ray a w (0:ℝ)) _ at h₁
    rw [h₂] at h₁
    apply D.mono (D.trans h₀ h₁)
    have hK : 2*2^P.card ≤ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hn)
    have hp : 1 ≤ 2*(1+(0-t))^N :=
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith))
    have ht' : 1+(0-t) ≤ (1+H)*(1+R) := by unfold t; nlinarith only [mul_nonneg hH hr]
    calc
      _ ≤ 2*(2*(1+(0-t))^N)^K := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp hK) (by norm_num)
      _ ≤ 2*(2*((1+H)*(1+R))^N)^K := by gcongr
      _ = _ := by simp only [A,mul_pow,← pow_mul,mul_assoc]
  have hm := D.trans (hb false) (D.symm (hb true))
  rw [← pow_two,mul_pow,← pow_mul] at hm
  exact hm

end
end ZilberPink.Coordinates.PunctureChain
