import ZilberPink.CycloCover
import ZilberPink.NearbyRoots

/-!
# A uniform bound on the entire orbit of a perturbed cyclotomic root
-/

namespace ZilberPink.BoxHilbert

open Polynomial
noncomputable section

open CycloSpecialization

structure Small (x : ℂ) : Prop where
  integral : IsIntegral ℤ x
  bound : ∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ 2

theorem small_of_eval {q : Polynomial ℂ} (hq : q.Monic) (hd : 0 < q.natDegree)
    {n : ℕ} (hn : 0 < n) (hr : q ∣ X^n - 1) {ζ x : ℂ} {m : ℕ} (hm : 0 < m)
    (hz : IsPrimitiveRoot ζ m) (hx : q.eval x = ζ) : Small x := by
  have hroot (t : ℂ) (ht : q.IsRoot t) : t ^ n = 1 := by
    obtain ⟨v,hv⟩ := hr
    have he := congrArg (eval t) hv
    simp only [eval_sub,eval_pow,eval_X,eval_one,eval_mul,show q.eval t = 0 from ht,zero_mul] at he
    exact sub_eq_zero.mp he
  have hi (j : ℕ) : IsIntegral ℤ (q.coeff j) := by
    refine isIntegral_coeff_of_factors q (by rw [hq]; exact isIntegral_one) (IsAlgClosed.splits _) ?_ j
    intro t ht
    exact ⟨X^n-C 1,monic_X_pow_sub_C _ hn.ne',by simp [hroot t ht]⟩
  have hlt : (C ζ).degree < q.degree :=
    degree_lt_degree (by simpa using hd)
  constructor
  · apply IsIntegral.of_aeval_monic_of_isIntegral_coeff (hq.sub_of_left hlt)
      (by rw [natDegree_sub_C]; exact hd.ne')
    · simp [hx,isIntegral_zero]
    · intro j
      rw [coeff_sub]
      apply (hi j).sub
      by_cases h : j = 0
      · simp [h,hz.isIntegral hm]
      · simp [coeff_C,h,isIntegral_zero]
  intro σ
  let p := q.map σ.toRingHom
  have hp : p.Monic := hq.map _
  have he : ‖p.eval (σ x)‖ = 1 := by
    rw [show p.eval (σ x) = σ (q.eval x) from (eval_map _ _).trans (eval₂_at_apply _ _),hx]
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,hz.pow_eq_one,map_one]) hm.ne'
  by_contra! h
  have hε : 1 < ‖σ x‖ - 1 := by linarith
  have hv : ‖p.eval (σ x)‖ < ‖p.leadingCoeff‖ * (‖σ x‖-1)^p.natDegree := by
    rw [he,hp,norm_one,one_mul,show p.natDegree = q.natDegree from hq.natDegree_map _]
    exact one_lt_pow₀ hε hd.ne'
  obtain ⟨w,hw,hw'⟩ := Specialization.exists_root_of_small_value p (σ x) (by linarith) hv
  have hy : q.IsRoot (σ.symm w) := by
    apply σ.injective
    rw [map_zero,← show p.eval (σ (σ.symm w)) = σ (q.eval (σ.symm w)) from
      (eval_map _ _).trans (eval₂_at_apply _ _),σ.apply_symm_apply]
    exact hw'
  have hw₁ : ‖w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by
    rw [← σ.apply_symm_apply w,← map_pow,hroot _ hy,map_one]) hn.ne'
  rw [Metric.mem_ball,dist_comm,dist_eq_norm] at hw
  linarith [norm_sub_norm_le (σ x) w]

end
end ZilberPink.BoxHilbert
