import ZilberPink.DirichletWeightedAdjoint

/-!
# A uniform bound on the mass of short mesh iterations
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Filter Set MeasureTheory
open scoped Topology ContDiff
noncomputable section

theorem mass_nonneg (c : ℂ) (s : ℝ) (i : Fin 4) : 0 ≤ mass c s i := by unfold mass; positivity

theorem mass_sum (c : ℂ) (s : ℝ) : ∑ i, mass c s i = 1 + 2*‖c‖^2*(s^2/4) := by
  simp [mass,coef,Fin.sum_univ_succ,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem shift_step (c : ℂ) (g : ℂ → ℝ) (s a : ℝ) (x : ℂ) :
    step c (fun y => g y+a) (s,x) = step c g (s,x)+(1+2*‖c‖^2*(s^2/4))*a := by
  simp only [step_sum,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,mass_sum]

variable {K : Set ℂ} {f g : ℂ → ℝ} {M s : ℝ} {c : ℂ}

theorem step_mass (hk : IsCompact K) (hf : Continuous f) (hg : Continuous g)
    (hm : ∀ a : ℂ, (∫ x in K, f (x+a)) ≤ M)
    (hs : ∀ y, g y ≤ step c f (s,y) + s^2/4) (a : ℂ) :
    (∫ x in K, g (x+a)) ≤ (1+2*‖c‖^2*(s^2/4))*M + volume.real K*(s^2/4) := by
  let F := fun x => step c f (s,x+a)
  have hF : Continuous F := (step_continuous hf c s).comp (continuous_id.add continuous_const)
  have hG : Continuous (fun x : ℂ => g (x+a)) := hg.comp (continuous_id.add continuous_const)
  let L := fun i x => mass c s i * f (x+(a+s • direction i))
  have hL (i : Fin 4) : IntegrableOn (L i) K :=
    (continuous_const.mul (hf.comp (continuous_id.add continuous_const))).continuousOn.integrableOn_compact hk
  have h1 : (∫ x in K, F x) ≤ (1+2*‖c‖^2*(s^2/4))*M := by
    have he (x : ℂ) : F x = ∑ i, L i x := by simp only [F,L,step_sum,add_assoc]
    simp_rw [he]
    rw [integral_finsetSum _ (fun i _ => hL i),← mass_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    unfold L
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hm _) (mass_nonneg _ _ _)
  calc
    _ ≤ ∫ x in K, F x + s^2/4 := setIntegral_mono_on (hG.continuousOn.integrableOn_compact hk)
      ((hF.add continuous_const).continuousOn.integrableOn_compact hk) hk.isClosed.measurableSet (fun _ _ => hs _)
    _ = (∫ x in K, F x) + volume.real K*(s^2/4) := by
      rw [integral_add (hF.continuousOn.integrableOn_compact hk) (integrableOn_const hk.measure_ne_top),
        setIntegral_const,smul_eq_mul]
    _ ≤ _ := add_le_add h1 le_rfl

theorem iterate_mass (hk : IsCompact K) {G : ℕ → ℂ → ℝ} (hG : ∀ j, Continuous (G j))
    (hm : ∀ a : ℂ, (∫ x in K, G 0 (x+a)) ≤ M)
    (hs : ∀ j y, G (j+1) y ≤ step c (G j) (s,y) + s^2/4) {j : ℕ} (hj : (j:ℝ)*(s^2/4) ≤ 1) :
    (∫ x in K, G j x) ≤ (|M|+volume.real K)*Real.exp (1+2*‖c‖^2) := by
  let A := |M|+volume.real K
  have ha : 0 ≤ A := add_nonneg (abs_nonneg _) measureReal_nonneg
  let t := s^2/4
  have ht : 0 ≤ t := by unfold t; positivity
  let c' := 1+2*‖c‖^2
  have hc : 0 ≤ c' := by unfold c'; positivity
  have he (n : ℕ) : ∀ a : ℂ, (∫ x in K, G n (x+a)) ≤ A * Real.exp (c'*((n:ℝ)*t)) := by
    induction n with
    | zero =>
      simpa only [Nat.cast_zero,zero_mul,mul_zero,Real.exp_zero,mul_one] using
        (show ∀ a, (∫ x in K,G 0 (x+a)) ≤ A from fun a =>
          (hm a).trans ((le_abs_self _).trans (le_add_of_nonneg_right measureReal_nonneg)))
    | succ n ih =>
      intro a
      let L := A * Real.exp (c'*((n:ℝ)*t))
      have hL : A ≤ L := le_mul_of_one_le_right ha (Real.one_le_exp (by positivity))
      have hK : volume.real K ≤ L := (le_add_of_nonneg_left (abs_nonneg M)).trans hL
      have h1 := step_mass hk (hG n) (hG (n+1)) ih (hs n) a
      have h2 := mul_le_mul_of_nonneg_right hK ht
      have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c'*t)) (ha.trans hL)
      have h4 : A*Real.exp (c'*((↑(n+1):ℝ)*t)) = L * Real.exp (c'*t) := by
        rw [show c'*((↑(n+1):ℝ)*t) = c'*((n:ℝ)*t)+c'*t by push_cast; ring,Real.exp_add]
        exact (mul_assoc _ _ _).symm
      rw [h4]
      change _ ≤ (1+2*‖c‖^2*t)*L + volume.real K*t at h1
      have h5 : L*(c'*t+1) = (1+2*‖c‖^2*t)*L+L*t := by unfold c'; ring
      rw [h5] at h3
      exact h1.trans ((add_le_add le_rfl h2).trans h3)
  have h0 := he j 0
  simp only [add_zero] at h0
  exact h0.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_of_le_one_right hc hj)) ha)

end
end ZilberPink.Energy.Dirichlet.Weighted
