import ZilberPink.EllipticMotionCompose

/-! The Taylor series of quotients with nonzero denominator are conjugate coefficient by coefficient. -/

namespace ZilberPink.OrbitDescent.Jet.GermPair

open Set Filter
open scoped Topology
noncomputable section

variable {σ : ArithmeticAut} {f g u v : ℂ → ℂ}

theorem at_zero (h : GermPair σ f g) : σ (f 0) = g 0 := by
  simpa only [iteratedDeriv_zero] using h.derivatives 0

theorem add (h : GermPair σ f g) (k : GermPair σ u v) :
    GermPair σ (fun z => f z + u z) (fun z => g z + v z) := by
  refine ⟨h.left.add k.left,h.right.add k.right,fun n => ?_⟩
  rw [iteratedDeriv_fun_add h.left.contDiffAt k.left.contDiffAt,
    iteratedDeriv_fun_add h.right.contDiffAt k.right.contDiffAt,map_add,h.derivatives,k.derivatives]

theorem neg (h : GermPair σ f g) : GermPair σ (fun z => -f z) (fun z => -g z) := by
  simpa only [map_zero,zero_sub] using (const σ 0).sub h

theorem inv (h : GermPair σ f g) (hf : f 0 ≠ 0) :
    GermPair σ (fun z => (f z)⁻¹) (fun z => (g z)⁻¹) := by
  have hg : g 0 ≠ 0 := by rw [←h.at_zero];exact (map_ne_zero σ).mpr hf
  have ha : AnalyticAt ℂ (fun z => (f z)⁻¹) 0 := h.left.inv hf
  have hb : AnalyticAt ℂ (fun z => (g z)⁻¹) 0 := h.right.inv hg
  have h₁ : (fun t => (f t)⁻¹ * f t) =ᶠ[𝓝 0] fun _ => 1 :=
    (h.left.continuousAt.eventually_ne hf).mono fun _ hh => inv_mul_cancel₀ hh
  have h₂ : (fun t => (g t)⁻¹ * g t) =ᶠ[𝓝 0] fun _ => 1 :=
    (h.right.continuousAt.eventually_ne hg).mono fun _ hh => inv_mul_cancel₀ hh
  refine ⟨ha,hb,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he : σ (iteratedDeriv n (fun t => (f t)⁻¹ * f t) 0) =
        iteratedDeriv n (fun t => (g t)⁻¹ * g t) 0 := by
      rw [h₁.iteratedDeriv_eq n,h₂.iteratedDeriv_eq n]
      simpa only [map_one] using (const σ 1).derivatives n
    rw [iteratedDeriv_fun_mul ha.contDiffAt h.left.contDiffAt,
      iteratedDeriv_fun_mul hb.contDiffAt h.right.contDiffAt,map_sum,Finset.sum_range_succ,Finset.sum_range_succ] at he
    have heq : (∑ i ∈ Finset.range n, σ ((n.choose i : ℂ) * iteratedDeriv i (fun t => (f t)⁻¹) 0 *
        iteratedDeriv (n-i) f 0)) = ∑ i ∈ Finset.range n, (n.choose i : ℂ) * iteratedDeriv i (fun t => (g t)⁻¹) 0 *
        iteratedDeriv (n-i) g 0 := by
      exact Finset.sum_congr rfl fun i hi => by rw [map_mul,map_mul,map_natCast,ih i (Finset.mem_range.mp hi),h.derivatives]
    rw [heq] at he
    have hc := add_left_cancel he
    simp only [Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,iteratedDeriv_zero,map_mul,h.at_zero] at hc
    exact mul_right_cancel₀ hg hc

theorem div (h : GermPair σ f g) (k : GermPair σ u v) (hu : u 0 ≠ 0) :
    GermPair σ (fun z => f z / u z) (fun z => g z / v z) := by
  simpa only [div_eq_mul_inv] using h.mul (k.inv hu)

end
end ZilberPink.OrbitDescent.Jet.GermPair
