import ZilberPink.ABJClear
import ZilberPink.ABEJetOrder

/-!
# Maximum vanishing order on a rational curve
-/

namespace ZilberPink.Coordinates.Jets

open Filter Module MvPolynomial
open scoped Topology
noncomputable section

open Asymptotics

private theorem degree_test {p : Polynomial ℂ} {m : ℕ} (hd : p.natDegree < m)
    (h : (fun t => p.eval t) =O[𝓝 (0 : ℂ)] fun t => ‖t‖^m) : p = 0 := by
  by_contra hp
  let k := p.rootMultiplicity 0
  obtain ⟨q,he,hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  have h₀ : q.eval 0 ≠ 0 := fun h => hq (Polynomial.dvd_iff_isRoot.mpr h)
  rw [Polynomial.C_0,sub_zero] at he
  change p = Polynomial.X^k * q at he
  have hk : k < m := by
    have hb : Polynomial.X^k ∣ p := ⟨q,he⟩
    have ht := Polynomial.natDegree_le_of_dvd hb hp
    rw [Polynomial.natDegree_X_pow] at ht
    exact ht.trans_lt hd
  obtain ⟨C,hC⟩ := h.bound
  have hv : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖q.eval t‖ ≤ C * ‖t‖^(m-k) := by
    filter_upwards [hC.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
    apply le_of_mul_le_mul_left _ (pow_pos (norm_pos_iff.mpr hn) k)
    rw [he,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,norm_mul,norm_pow,
      norm_pow,norm_norm] at ht
    rwa [mul_left_comm,← pow_add,Nat.add_sub_of_le hk.le]
  have ht : Tendsto (fun t : ℂ => C * ‖t‖^(m-k)) (𝓝[≠] 0) (𝓝 0) := by
    have h : Continuous (fun t : ℂ => C * ‖t‖^(m-k)) := by fun_prop
    simpa only [norm_zero,zero_pow (Nat.sub_ne_zero_of_lt hk),mul_zero] using
      (h.tendsto 0).mono_left nhdsWithin_le_nhds
  exact h₀ (tendsto_nhds_unique ((q.continuous.tendsto 0).mono_left nhdsWithin_le_nhds)
    (squeeze_zero_norm' hv ht))

theorem CurveBound.zero_of_order {ι : Type} [Fintype ι] {D : Polynomial ℂ} {m b : ℕ}
    {f : ℂ → ι → ℂ} (hf : CurveBound D m f) (h₀ : D.eval 0 ≠ 0) (h₁ : D.eval 1 ≠ 0)
    {q : MvPolynomial ι ℂ} (hq : q.totalDegree ≤ b)
    (hv : (fun t => eval (f t) q) =O[𝓝 (0 : ℂ)] fun t => ‖t‖^(b*m+1)) : eval (f 1) q = 0 := by
  obtain ⟨p,hp,he⟩ := hf.clear hq
  have hz : p = 0 := by
    apply degree_test (Nat.lt_succ_of_le hp)
    have hd := ((D.continuous.pow b).tendsto 0).isBigO_one ℝ
    have h := hv.mul hd
    simp only [mul_one] at h
    exact h.congr' ((D.continuous.continuousAt.eventually_ne h₀).mono fun t ht => (he t ht).symm)
      (EventuallyEq.rfl)
  have h := (he 1 h₁).symm
  rw [hz,Polynomial.eval_zero] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ h₁)

end
end ZilberPink.Coordinates.Jets
