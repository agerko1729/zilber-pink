import ZilberPink.HiggsGermBoundary
import ZilberPink.ACHParameter
import ZilberPink.ACBDescent
import ZilberPink.PlaneVariationPole

/-!
# Logarithmic majorants after ramification

The order of the ramification may depend on the end.
-/

namespace ZilberPink.Coordinates.HiggsGerm

open Filter HodgeMinors PlaneVariation Energy.Hermitian.EndCover
open scoped Topology
noncomputable section

def Slow (f : ℂ → ℝ) : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ), 0 ≤ f t ∧ f t ≤ C * (1+‖logCoord t‖)^N

theorem Slow.decay {f : ℂ → ℝ} (h : Slow f) (n : ℕ) :
    Tendsto (fun t => ‖t‖ * f t ^ n) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨C,N,hC,h⟩ := h
  have hL := logCoord_growth (l := 𝓝[≠] (0:ℂ)) (t := id) nhdsWithin_le_nhds self_mem_nhdsWithin
  have he : Tendsto (fun t => (C * 2^N)^n * (‖t‖ * ‖logCoord t‖^(N*n))) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [id_eq,Function.comp_apply,norm_mul,norm_pow,norm_zero,mul_zero] using
      ((hL.small (N*n)).norm.const_mul ((C * 2^N)^n))
  refine squeeze_zero' (h.mono fun _ ht => mul_nonneg (norm_nonneg _) (pow_nonneg ht.1 _)) ?_ he
  filter_upwards [h,hL.large.eventually (eventually_ge_atTop 1)] with t ht hl
  change 1 ≤ ‖logCoord t‖ at hl
  have hi : 1 + ‖logCoord t‖ ≤ 2 * ‖logCoord t‖ := by linarith
  have hu := ht.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi N) hC)
  calc
    _ ≤ ‖t‖ * (C * (2 * ‖logCoord t‖)^N)^n := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht.1 hu n) (norm_nonneg _)
    _ = _ := by rw [mul_pow 2,← mul_assoc C,mul_pow,pow_mul]; ring

theorem Subpower.of_ramified {D : Finset ℂ} {u : ℂ → ℝ}
    (h : ∀ q : Pole D, ∃ m : ℕ, 0 < m ∧ Slow (fun t => u (q.back (q.scale * t^m)))) :
    Subpower D u := by
  have hc (q : Pole D) (n : ℕ) : ContinuousAt (fun t => ‖t‖ * (u (q.back t))^n) 0 := by
    obtain ⟨m,hm,hf⟩ := h q
    have he : Filter.map (fun t => q.scale * t^m) (𝓝 0) = 𝓝 0 := by
      rw [show (fun t => q.scale * t^m) = powerDisk 0 q.radius.r m by funext t; simp [powerDisk,Pole.scale]]
      exact map_nhds_powerDisk q.radius.pos hm
    have hk : ContinuousAt (fun t => ‖q.scale * t^m‖ * (u (q.back (q.scale * t^m)))^n) 0 := by
      rw [continuousAt_iff_punctured_nhds,zero_pow hm.ne',mul_zero,norm_zero,zero_mul]
      have hh : ContinuousAt (fun t : ℂ => ‖q.scale‖ * ‖t‖^(m-1)) 0 := by fun_prop
      have hl := (hh.tendsto.mono_left nhdsWithin_le_nhds).mul (hf.decay n)
      rw [mul_zero] at hl
      refine hl.congr' (.of_forall fun t => ?_)
      dsimp only
      rw [norm_mul,norm_pow,show ‖t‖^m = ‖t‖^(m-1)*‖t‖ by rw [← pow_succ,Nat.sub_add_cancel hm]]
      ring
    unfold ContinuousAt at hk ⊢
    simp only [zero_pow hm.ne',mul_zero] at hk
    rw [← he,tendsto_map'_iff]
    exact hk
  refine ⟨fun p hp n => ?_,hc none⟩
  let q : Pole D := some ⟨p,hp⟩
  have he : ContinuousAt q.u p := (q.analytic_u (by simp [q])).continuousAt
  have hk := (hc q n).comp_of_eq he (sub_self p)
  simp only [Function.comp_def,Pole.back_u] at hk
  exact hk

end
end ZilberPink.Coordinates.HiggsGerm
