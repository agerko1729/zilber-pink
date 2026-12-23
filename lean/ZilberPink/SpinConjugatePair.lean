import ZilberPink.EllipticMotionCompose
import ZilberPink.SpinGraphBranch

/-! Transfer of the conic identity and the nonstationary period ratio. -/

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

/-! ## Conjugating the conic and its moving ratio -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Infinitesimal Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open OrbitDescent.Jet
variable {σ : ArithmeticAut} {G G' : ℂ → Mat 3} {H H' : ℂ → Mat 2}

private theorem paired_inverse (h : ∀ i j, GermPair σ (fun t => H t i j) (fun t => H' t i j))
    (hd : (H 0).det ≠ 0) (i j : Fin 2) :
    GermPair σ (fun t => (H t)⁻¹ i j) (fun t => (H' t)⁻¹ i j) := by
  have he : GermPair σ (fun t => (H t).det) (fun t => (H' t).det) := by
    simp only [det_fin_two]
    exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  have hk : GermPair σ (fun t => (H t).adjugate i j) (fun t => (H' t).adjugate i j) := by
    fin_cases i <;> fin_cases j <;> simp only [adjugate_fin_two]
    · exact h 1 1
    · exact (h 0 1).neg
    · exact (h 1 0).neg
    · exact h 0 0
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact (he.inv hd).mul hk

theorem paired_conic {j : Fin 3}
    (hg : ∀ i j, GermPair σ (fun t => G t i j) (fun t => G' t i j))
    (hh : ∀ i j, GermPair σ (fun t => H t i j) (fun t => H' t i j))
    (hd : (H 0).det ≠ 0) (hu : (H 0)⁻¹ 1 0 ≠ 0)
    (he : ∀ᶠ t in 𝓝 0, Related j (G t) (H t)) (hm : deriv (fun t => tau (H t)) 0 ≠ 0) :
    (H' 0)⁻¹ 1 0 ≠ 0 ∧ (∀ᶠ t in 𝓝 0, Related j (G' t) (H' t)) ∧ deriv (fun t => tau (H' t)) 0 ≠ 0 := by
  have h₀ := paired_inverse hh hd 0 0
  have h₁ := paired_inverse hh hd 1 0
  have ht : GermPair σ (fun t => tau (H t)) (fun t => tau (H' t)) := h₀.div h₁ hu
  refine ⟨(h₁.at_zero ▸ (map_ne_zero σ).mpr hu),?_,ht.derivative.at_zero ▸ (map_ne_zero σ).mpr hm⟩
  apply eventually_all.mpr
  intro i
  by_cases hi : i = j
  · exact Eventually.of_forall fun _ h => (h hi).elim
  have h : GermPair σ (fun t => (G t * sym (H t)⁻¹) i 0) (fun t => (G' t * sym (H' t)⁻¹) i 0) := by
    simp only [mul_apply,Fin.sum_univ_three,sym,pow_two]
    exact (((hg i 0).mul (h₀.mul h₀)).add ((hg i 1).mul (h₀.mul h₁))).add ((hg i 2).mul (h₁.mul h₁))
  exact (h.zero_iff.mp (he.mono fun _ h => h i hi)).mono fun _ h _ => h

end
end ZilberPink.Fuchsian.SpinSquare
