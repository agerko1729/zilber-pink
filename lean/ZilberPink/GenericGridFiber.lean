import ZilberPink.GenericGridRadius
import ZilberPink.AAPProjection

/-!
# Separation of low equations on every point of a selected fiber
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Coordinates MvPolynomial PrimeChart GenericGrid Separation
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x y : ℕ → Vec n}
variable (N : MaximalSystem L u x) (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (j : Fin (dimension N.s) ↪ Fin n) {v : ℕ → Vec (dimension N.s)} (hv : Uniform L u g v)

include hu hv

private theorem separated_equation {q : ℕ → JetRing n} (hq : LowHeight L u q) :
    ∃ M : ℕ → ℝ, (∀ a, 0 < M a) ∧ Moderate L u g (fun a => (M a:ℂ)) ∧ ∀ᶠ a in (L : Filter ℕ),
      ∃ f : Polynomial (Pol (dimension N.s)), f ≠ 0 ∧ SeparatedCoeffs f (M a) (v a) ∧
        ∀ y ∈ PrimeChart.locus (N.prime a), (f.map (eval (y ∘ j))).IsRoot (eval y (q a)) := by
  obtain ⟨f,hl,hf⟩ := N.exists_low_relation hu.2 j q hq
  obtain ⟨b,hb,ht⟩ := hl.exists_budget
  obtain ⟨M,hM,hm,he⟩ := hv _ hb
  refine ⟨M,hM,hm,?_⟩
  filter_upwards [hf,ht,he] with a hf ht he
  refine ⟨finSuccEquiv ℂ _ (f a),?_,fun i => he _ (test_split ht i),fun y hy => ?_⟩
  · exact (map_ne_zero_iff (finSuccEquiv ℂ _) (finSuccEquiv ℂ _).injective).mpr hf.1
  exact (eval_eq_eval_mv_eval' _ _ _).symm.trans (hf.2 y hy)

theorem uniform_fiber_bound {q : ℕ → JetRing n} (hq : LowHeight L u q) :
    ∃ B : ℕ → ℝ, (∀ a, 0 < B a) ∧ Moderate L u g (fun a => (B a:ℂ)) ∧ ∀ᶠ a in (L : Filter ℕ),
      ∀ y ∈ PrimeChart.locus (N.prime a), y ∘ j = v a → ‖eval y (q a)‖ ≤ B a ∧
        (q a ∉ (N.prime a).asIdeal → (B a)⁻¹ ≤ ‖eval y (q a)‖) := by
  obtain ⟨M,hM,hm,h⟩ := N.separated_equation hu j hv hq
  refine ⟨fun a => M a * M a + 1,fun a => by nlinarith only [sq_nonneg (M a)],?_,?_⟩
  · simpa only [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one] using
      (hm.mul hu hm).add hu (moderate_one L u g)
  filter_upwards [h] with a ha y hy hj
  obtain ⟨f,hf,he,hh⟩ := ha
  rw [← hj] at he
  have hb := he.bounds hf (hM a) (hh y hy)
  exact ⟨hb.1,fun hn => hb.2 (he.avoids hf (hM a) hh hy hn)⟩

theorem uniform_fiber_nonempty (hj : ∀ᶠ a in (L : Filter ℕ),
    (PrimeSpectrum.comap (rename j).toRingHom (N.prime a)).asIdeal = ⊥) :
    ∀ᶠ a in (L : Filter ℕ), ∃ y ∈ PrimeChart.locus (N.prime a), y ∘ j = v a := by
  choose M hM hm he using fun i : Fin n => N.separated_equation hu j hv (lowHeight_X hu.2 i)
  filter_upwards [hj,eventually_all.mpr he] with a hj he
  let B := 1 + ∑ i, M i a
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (hM i a).le)
  apply exists_lift_of_separated hB
  · intro p hp
    rw [hj,Ideal.mem_bot] at hp
    rw [hp,map_zero]
  intro i
  obtain ⟨f,hf,hs,hi⟩ := he i
  have hb : M i a ≤ B := (Finset.single_le_sum (fun k _ => (hM k a).le) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)
  refine ⟨f,hf,fun k => ⟨(hs k).1.trans hb,fun hn => (inv_anti₀ (hM i a) hb).trans ((hs k).2 hn)⟩,?_⟩
  simpa only [eval_X] using hi

end
end ZilberPink.Precision.Locus.MaximalSystem
