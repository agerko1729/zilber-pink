import ZilberPink.AAOTest
import ZilberPink.AAOLift
import ZilberPink.ZLTests

/-!
# Simultaneous separation on an affine prime locus

One target works for every low polynomial sequence admitting
a low relation over a fixed dominant projection. The estimates
then hold for every point of the selected fiber.
-/

namespace ZilberPink.Precision

open Filter Coordinates MvPolynomial PrimeChart

variable {n d : ℕ} {l : Filter ℕ} {u : ℕ → ℕ}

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

private theorem choose_sequence {α : Type} [Nonempty α] {p : ℕ → α → Prop}
    (h : ∀ᶠ a in l, ∃ x, p a x) : ∃ x : ℕ → α, ∀ᶠ a in l, p a (x a) := by
  classical
  let x (a : ℕ) := if h : ∃ y, p a y then h.choose else Classical.arbitrary α
  exact ⟨x,h.mono fun a ha => by rw [show x a = ha.choose from dif_pos ha]; exact ha.choose_spec⟩

theorem exists_separated_fiber (P : ℕ → Spec n) (hu : Tendsto u l atTop) (j : Fin d ↪ Fin n)
    (hj : ∀ᶠ a in l, (PrimeSpectrum.comap (rename j).toRingHom (P a)).asIdeal = ⊥)
    (hr : ∀ q : ℕ → Pol n, LowHeight l u q → ∃ f : ℕ → Pol (d+1), LowHeight l u f ∧
      ∀ᶠ a in l, f a ≠ 0 ∧ ∀ y ∈ PrimeChart.locus (P a), eval (Fin.cons (eval y (q a)) (y ∘ j)) (f a) = 0) :
    ∃ (y : ℕ → Vec n) (C : ℕ), (∀ᶠ a in l, y a ∈ PrimeChart.locus (P a)) ∧
      ∀ (q : ℕ → Pol n), LowHeight l u q → ∀ᶠ a in l,
        ‖eval (y a) (q a)‖ ≤ Real.exp ((u a : ℝ)^C) ∧
        (q a ∉ (P a).asIdeal → Real.exp (-((u a : ℝ)^C)) ≤ ‖eval (y a) (q a)‖) := by
  obtain ⟨c,hc⟩ := exists_separated_grid d
  obtain ⟨x,hx⟩ := choose_sequence (hu.eventually hc)
  let M := fun a => Real.exp ((u a : ℝ)^c)
  have hq (q : ℕ → Pol n) (hq : LowHeight l u q) : ∀ᶠ a in l,
      ∃ f : Polynomial (Pol d), f ≠ 0 ∧ SeparatedCoeffs f (M a) (x a) ∧
        ∀ y ∈ PrimeChart.locus (P a), (f.map (eval (y ∘ j))).IsRoot (eval y (q a)) := by
    obtain ⟨f,hl,hf⟩ := hr q hq
    filter_upwards [hf,hl.eventually_tests,hx] with a hf ht hx
    refine ⟨finSuccEquiv ℂ d (f a),?_,fun i => ?_,fun y hy => ?_⟩
    · exact (map_ne_zero_iff (finSuccEquiv ℂ d) (finSuccEquiv ℂ d).injective).mpr hf.1
    · simpa only [Real.exp_neg] using hx _ (test_split ht i)
    exact (eval_eq_eval_mv_eval' _ _ _).symm.trans (hf.2 y hy)
  have hi := eventually_all.mpr (fun i : Fin n => hq (fun _ => X i) (lowHeight_X hu i))
  have he : ∀ᶠ a in l, ∃ y ∈ PrimeChart.locus (P a), y ∘ j = x a := by
    filter_upwards [hj,hi] with a hj hi
    apply exists_lift_of_separated (M := M a) (Real.exp_pos _) _ (by simpa only [eval_X] using hi)
    intro p hp
    rw [hj,Ideal.mem_bot] at hp
    rw [hp,map_zero]
  obtain ⟨y,hy⟩ := choose_sequence he
  refine ⟨y,c+1,hy.mono (fun _ h => h.1),fun q hl => ?_⟩
  filter_upwards [hy,hq q hl,hu.eventually (eventually_ge_atTop 3)] with a hy hq hk
  obtain ⟨f,hf,hs,he⟩ := hq
  rw [← hy.2] at hs
  have hb := hs.bounds hf (Real.exp_pos _) (he _ hy.1)
  have hc := root_cost c (u a) hk
  refine ⟨hb.1.trans hc,fun hn => ?_⟩
  have hn' := hs.avoids hf (Real.exp_pos _) he hy.1 hn
  rw [Real.exp_neg]
  exact (inv_anti₀ (by positivity) hc).trans (hb.2 hn')

end ZilberPink.Precision
