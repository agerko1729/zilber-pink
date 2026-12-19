import ZilberPink.FineRadius

/-!
# Exact algebraic equations on a moving sheet

Every equation of the complex chart prime holds on
the entire polydisk. The projection to independent
coordinates has trivial contraction.
-/

namespace ZilberPink.Precision.Locus

open Filter Metric Coordinates Separation MvPolynomial
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x : ℕ → Vec n}
    (N : MaximalSystem L u x)

namespace MaximalSystem.FineSheet

variable {N} {a : ℕ} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ} (F : N.FineSheet a j R)

include F in
theorem center_equations (i : Fin n) (hi : i ∈ N.s) : eval (x a) (N.p a i) = 0 := by
  simpa only [F.center] using F.equations (x a ∘ j) (mem_ball_self F.pos) i hi

theorem prime_iff (p : JetRing n) :
    p ∈ (N.prime a).asIdeal ↔ ∀ t ∈ ball (x a ∘ j) R, eval (F.lift t) p = 0 := by
  let C := N.chart a
  have h₀ := mem_ball_self (x := x a ∘ j) F.pos
  change (∀ᶠ w in 𝓝 0, eval (C.c w) p = 0) ↔ _
  constructor
  · intro h t ht
    have hq : Tendsto C.q (𝓝 (x a)) (𝓝 0) := C.zero ▸ C.back.continuousAt.tendsto
    have hf : Tendsto F.lift (𝓝 (x a ∘ j)) (𝓝 (x a)) := by
      simpa only [F.center] using (F.analytic _ h₀).continuousAt.tendsto
    have he : (fun u => eval (F.lift u) p) =ᶠ[𝓝 (x a ∘ j)] 0 := by
      filter_upwards [hf.eventually C.recovers,hf.eventually (hq.eventually h),isOpen_ball.mem_nhds h₀] with u hu hz hv
      have hw : values (N.p a) (F.lift u) - values (N.p a) (x a) ∈ free N.s :=
        fun i hi => sub_eq_zero.mpr ((F.equations _ hv i hi).trans (F.center_equations i hi).symm)
      rwa [hu hw] at hz
    have ha : AnalyticOnNhd ℂ (fun u => eval (F.lift u) p) (ball (x a ∘ j) R) :=
      fun u hu => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (F.analytic u hu)) p
    exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected h₀ he ht
  intro h
  have hc : Tendsto C.c (𝓝 0) (𝓝 (x a)) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
  have hp : ∀ᶠ y in 𝓝 (x a), y ∘ j ∈ ball (x a ∘ j) R :=
    (selectMap j).continuous.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds h₀)
  have hr : 0 < 32*((1+(dimension N.s:ℝ))*R) := by have := F.pos; positivity
  filter_upwards [C.equation,hc.eventually hp,hc.eventually (ball_mem_nhds _ hr)] with w he hp hw
  have hz (i) (hi : i ∈ N.s) : eval (C.c w) (N.p a i) = 0 := by
    have ht := (range_directions _ _).mp ⟨w,rfl⟩ i hi
    change values (N.p a) (C.c w) i = 0
    rw [he,Pi.add_apply,ht,add_zero]
    exact F.center_equations i hi
  simpa only [F.recovers _ hw hz] using h _ hp

theorem mem_locus {t} (h : t ∈ ball (x a ∘ j) R) : F.lift t ∈ PrimeChart.locus (N.prime a) :=
  fun p hp => (F.prime_iff p).mp hp t h

include F in
theorem contraction : (PrimeSpectrum.comap (rename j).toRingHom (N.prime a)).asIdeal = ⊥ := by
  apply bot_unique
  intro p hp
  change p = 0
  by_contra h
  obtain ⟨t,hn,ht⟩ := ((PrimeChart.frequently_eval_ne h _).and_eventually (ball_mem_nhds (x a ∘ j) F.pos)).exists
  have he := F.mem_locus ht (rename j p) hp
  rw [eval_rename,F.projects _ ht] at he
  exact hn he

end MaximalSystem.FineSheet
end
end ZilberPink.Precision.Locus
