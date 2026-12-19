import ZilberPink.GenericGridFiber

/-!
# Changing the center while preserving the exact complex prime
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Coordinates MvPolynomial PrimeChart GenericGrid Separation
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x y : ℕ → Vec n}
variable {N : MaximalSystem L u x}

/-- Every low test not in the prime remains nonnegligible at this point. -/
structure SeparatedAt (N : MaximalSystem L u x) (g : ℝ) (y : ℕ → Vec n) : Prop where
  mem : ∀ᶠ a in (L : Filter ℕ), y a ∈ PrimeChart.locus (N.prime a)
  moderate : ∀ i, Moderate L u g (fun a => y a i)
  detects : ∀ q : ℕ → JetRing n, LowHeight L u q →
    Negligible L u g (fun a => eval (y a) (q a)) → ∀ᶠ a in (L : Filter ℕ), q a ∈ (N.prime a).asIdeal

theorem SeparatedAt.gap (h : N.SeparatedAt g y) : Gap L u g y :=
  fun q hq hn => (h.mem.and (h.detects q hq hn)).mono fun _ h => h.1 _ h.2

private theorem prime_le_at (N : MaximalSystem L u x) (a : ℕ) (P : Spec n)
    (hy : x a ∈ PrimeChart.locus P) (h : ∀ i ∈ N.s, N.p a i ∈ P.asIdeal) : N.prime a ≤ P := by
  have hz : ∀ i ∈ N.s, eval (x a) (N.p a i) = 0 := fun i hi => hy _ (h i hi)
  intro p hp
  by_contra hn
  obtain ⟨v,⟨hv,he⟩,hh⟩ := ((frequently_mem_locus_ne P hy hn).and_eventually ((N.chart a).locus_iff hz)).exists
  exact he (hh.mpr (fun i hi => hv _ (h i hi)) p hp)

theorem SeparatedAt.prime (h : N.SeparatedAt g y) (hu : Tendsto u (L : Filter ℕ) atTop)
    (M : MaximalSystem L u y) : N.prime =ᶠ[(L : Filter ℕ)] M.prime := by
  have h₁ (i) (hi : i ∈ M.s) : ∀ᶠ a in (L : Filter ℕ), M.p a i ∈ (N.prime a).asIdeal := by
    apply h.detects _ (M.system.low i)
    exact (negligible_zero L u g).congr (M.system.zero.mono fun _ hz => (hz i hi).symm)
  have h₂ (i) (hi : i ∈ N.s) : ∀ᶠ a in (L : Filter ℕ), N.p a i ∈ (M.prime a).asIdeal := by
    apply (M.low_iff hu (N.system.low i)).mpr
    filter_upwards [h.mem,N.system.zero] with a hy hz
    exact hy _ ((N.chart a).row_mem hz hi)
  filter_upwards [h.mem,(eventually_all_finset _).mpr h₁,(eventually_all_finset _).mpr h₂] with a hy h₁ h₂
  have hm := M.prime_le_at a _ hy h₁
  exact le_antisymm (N.prime_le_at a _ (fun p hp => (N.chart a).center_mem p (hm hp)) h₂) hm

theorem separatedAt_of_uniform (N : MaximalSystem L u x) (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    {j : Fin (dimension N.s) ↪ Fin n} {v : ℕ → Vec (dimension N.s)} (hv : Uniform L u g v)
    (hy : ∀ᶠ a in (L : Filter ℕ), y a ∈ PrimeChart.locus (N.prime a) ∧ y a ∘ j = v a) :
    N.SeparatedAt g y := by
  refine ⟨hy.mono (fun _ h => h.1),fun i => ?_,fun q hq hn => ?_⟩
  · obtain ⟨B,hB,hm,h⟩ := N.uniform_fiber_bound hu j hv (lowHeight_X hu.2 i)
    apply hm.of_norm_le
    filter_upwards [hy,h] with a hy h
    simpa only [eval_X,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hB a)] using (h _ hy.1 hy.2).1
  by_contra he
  obtain ⟨B,hB,hm,h⟩ := N.uniform_fiber_bound hu j hv hq
  have hb : ∀ᶠ a in (L : Filter ℕ), (B a)⁻¹ ≤ ‖eval (y a) (q a)‖ := by
    filter_upwards [hy,h,Ultrafilter.eventually_not.mpr he] with a hy h hq
    exact (h _ hy.1 hy.2).2 hq
  apply (not_negligible_iff_inv hu).mpr _ hn
  refine ⟨hb.mono (fun a h => norm_pos_iff.mp ((inv_pos.mpr (hB a)).trans_le h)),hm.of_norm_le ?_⟩
  filter_upwards [hb] with a h
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hB a)]
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (hB a)) h

end
end ZilberPink.Precision.Locus.MaximalSystem
