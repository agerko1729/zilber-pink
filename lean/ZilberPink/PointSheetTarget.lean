import ZilberPink.AAOSeparated
import ZilberPink.QPTests

/-!
# A common target for different scales

The separated target in affine space is independent of the
scale. As in AAOBudget, the root estimate applies throughout
the fiber over that target.
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates MvPolynomial PrimeChart

variable {n d : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {z : ℕ → Vec n}

private theorem root_cost (c k : ℕ) (hk : 3 ≤ k) :
    Real.exp ((k : ℝ)^c)*Real.exp ((k : ℝ)^c)+1 ≤ Real.exp ((k : ℝ)^(c+1)) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : 1 ≤ (k : ℝ)^c := one_le_pow₀ (by linarith)
  rw [← Real.exp_add,pow_succ]
  let b := (k : ℝ)^c + (k : ℝ)^c
  calc
    Real.exp b + 1 ≤ Real.exp b * 2 := by
      have h : 1 ≤ Real.exp b := Real.one_le_exp (by unfold b; positivity)
      linarith
    _ ≤ Real.exp b * Real.exp 1 := by
      gcongr
      linarith [Real.add_one_le_exp (1 : ℝ)]
    _ ≤ _ := by
      rw [← Real.exp_add,Real.exp_le_exp]
      unfold b
      nlinarith only [h₁,mul_le_mul_of_nonneg_left hk' (show 0 ≤ (k : ℝ)^c by positivity)]

theorem MaximalSystem.target_fiber (N : MaximalSystem L u z)
    (hu : Tendsto u (L : Filter ℕ) atTop) (j : Fin d ↪ Fin n) (hd : dimension N.s = d)
    (hj : ∀ᶠ a in (L : Filter ℕ), (PrimeSpectrum.comap (rename j).toRingHom (N.prime a)).asIdeal = ⊥)
    (t : Vec d) (ht : Separation.Separated t) (ht' : ‖t‖ ≤ 1) :
    ∃ C : ℕ, (∀ᶠ a in (L : Filter ℕ), ∃ y ∈ PrimeChart.locus (N.prime a), y ∘ j = t) ∧
      ∀ (q : ℕ → Pol n), LowHeight L u q → ∀ᶠ a in (L : Filter ℕ),
        ∀ y ∈ PrimeChart.locus (N.prime a), y ∘ j = t →
          ‖eval y (q a)‖ ≤ Real.exp ((u a : ℝ)^C) ∧
          (q a ∉ (N.prime a).asIdeal → Real.exp (-((u a : ℝ)^C)) ≤ ‖eval y (q a)‖) := by
  let P := N.prime
  have hr (q : ℕ → Pol n) (hq : LowHeight L u q) : ∃ f : ℕ → Pol (d+1), LowHeight L u f ∧
      ∀ᶠ a in (L : Filter ℕ), f a ≠ 0 ∧ ∀ y ∈ PrimeChart.locus (P a),
        eval (Fin.cons (eval y (q a)) (y ∘ j)) (f a) = 0 := by
    subst d
    exact N.exists_low_relation hu j q hq
  let c := max (Separation.exponent d) 3
  have hx : ∀ᶠ a in (L : Filter ℕ), ∀ p ∈ tests (Fin d) (u a), ‖eval t p‖ ≤ Real.exp ((u a:ℝ)^c) ∧
      (p ≠ 0 → Real.exp (-((u a:ℝ)^c)) ≤ ‖eval t p‖) := by
    filter_upwards [hu.eventually ht.tests,hu.eventually (eventually_ge_atTop d),
      hu.eventually (eventually_ge_atTop 3)] with a ht hd ha p hp
    have ha' : (1:ℝ) ≤ u a := by exact_mod_cast (show 1 ≤ u a by omega)
    refine ⟨(Sampling.test_abs_le ha hd hp (ht'.trans ha')).trans ?_,fun hn => le_trans ?_ (ht p hp hn)⟩
    · refine (two_pow_le_exp _).trans (Real.exp_le_exp.mpr ?_)
      rw [Nat.cast_pow]
      exact pow_le_pow_right₀ ha' (le_max_right ..)
    exact Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_right₀ ha' (le_max_left ..)))
  let M := fun a => Real.exp ((u a : ℝ)^c)
  have hq (q : ℕ → Pol n) (hq : LowHeight L u q) : ∀ᶠ a in (L : Filter ℕ),
      ∃ f : Polynomial (Pol d), f ≠ 0 ∧ SeparatedCoeffs f (M a) t ∧
        ∀ y ∈ PrimeChart.locus (P a), (f.map (eval (y ∘ j))).IsRoot (eval y (q a)) := by
    obtain ⟨f,hl,hf⟩ := hr q hq
    filter_upwards [hf,hl.eventually_tests,hx] with a hf ht hx
    refine ⟨finSuccEquiv ℂ d (f a),?_,fun i => ?_,fun y hy => ?_⟩
    · exact (map_ne_zero_iff (finSuccEquiv ℂ d) (finSuccEquiv ℂ d).injective).mpr hf.1
    · simpa only [Real.exp_neg] using hx _ (test_split ht i)
    exact (eval_eq_eval_mv_eval' _ _ _).symm.trans (hf.2 y hy)
  have hi := eventually_all.mpr (fun i : Fin n => hq (fun _ => X i) (lowHeight_X hu i))
  have he : ∀ᶠ a in (L : Filter ℕ), ∃ y ∈ PrimeChart.locus (P a), y ∘ j = t := by
    filter_upwards [hj,hi] with a hj hi
    apply exists_lift_of_separated (M := M a) (Real.exp_pos _) _ (by simpa only [eval_X] using hi)
    intro p hp
    rw [hj,Ideal.mem_bot] at hp
    rw [hp,map_zero]
  refine ⟨c+1,he,fun q hl => ?_⟩
  filter_upwards [hq q hl,hu.eventually (eventually_ge_atTop 3)] with a hq hk y hy ht
  obtain ⟨f,hf,hs,he⟩ := hq
  rw [← ht] at hs
  have hb := hs.bounds hf (Real.exp_pos _) (he _ hy)
  have hc := root_cost c (u a) hk
  refine ⟨hb.1.trans hc,fun hn => ?_⟩
  have hn' := hs.avoids hf (Real.exp_pos _) he hy hn
  rw [Real.exp_neg]
  exact (inv_anti₀ (by positivity) hc).trans (hb.2 hn')

end ZilberPink.Precision.Locus
