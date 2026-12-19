import ZilberPink.ABMChart
import ZilberPink.ABMDepth

/-!
# Fixed tests after displacement

Negligible displacement in one chart preserves a lower
bound for the nonzero tests of any fixed budget in all
charts. The new exponent does not depend on the budget.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}
    {b y : ℕ → X} {c : ℕ}

theorem BaseSamples.fixed_separation (h : M.BaseSamples I u c j Z y)
    (hu : Tendsto u (I : Filter ℕ) atTop) (hm : ∀ i, Moderate I u c (fun a => M.chart j (y a) i)) (k : ℕ) :
    ∀ᶠ a in (I : Filter ℕ), M.SeparatedTests (Z a) k ((u a:ℝ)^(c+1)) (y a) := by
  classical
  have ht (i : Fin n) (q : JetRing n) (hq : q ∈ tests (Fin n) k) :
      ∀ᶠ a in (I : Filter ℕ), M.rep (y a) i ≠ 0 → q ∉ M.chartIdeal i (Z a : Set X) →
        Real.exp (-((u a:ℝ)^(c+1))) ≤ ‖eval (M.chart i (y a)) q‖ := by
    by_contra hn
    have hv := Ultrafilter.eventually_not.mpr hn
    push Not at hv
    obtain ⟨p,hp,d,_,hd,he⟩ := exists_homogeneous_test i hq
    have he' {x : X} (hi : M.rep x i ≠ 0) : eval (M.chart i x) p = eval (M.chart i x) q :=
      he _ (div_self hi)
    have hn' : Negligible I u c (fun a => eval (M.chart i (y a)) q) := by
      refine ⟨(c+1 : ℕ),by exact_mod_cast Nat.lt_succ_self c,?_⟩
      filter_upwards [hv] with a ha
      rw [Real.rpow_natCast]
      exact ha.2.2.le
    have hu' : 0 ≤ (c:ℝ) ∧ Tendsto u (I : Filter ℕ) atTop := ⟨Nat.cast_nonneg _,hu⟩
    have hs : Negligible I u c (fun a => eval (M.chart j (y a)) p) := by
      apply (((hm i).pow hu' d).mul_negligible hu' hn').congr
      filter_upwards [hv] with a ha
      rw [M.eval_chart_change hd ha.1,he' ha.1]
    have hl := lowHeight_const hu ((exists_test_iff p).mp ⟨_,hp⟩)
    obtain ⟨a,ha,hy,hp⟩ := (hv.and (h.mem.and (h.test _ hl hs))).exists
    have hp' := M.chartIdeal_homogeneous (j := i) hd hy.1 hy.2 ((M.mem_chartIdeal _ _ _).mpr hp)
    apply ha.2.1
    apply (M.mem_chartIdeal _ _ _).mpr
    intro x hx hi
    rw [← he' hi]
    exact (M.mem_chartIdeal _ _ _).mp hp' _ hx hi
  have hh (i) := (eventually_all_finset (tests_finite (Fin n) k).toFinset).mpr
    (fun p hp => ht i p ((tests_finite (Fin n) k).mem_toFinset.mp hp))
  filter_upwards [h.mem,eventually_all.mpr hh] with a ha hq
  exact ⟨ha.1,fun i hi p hp => hq i p ((tests_finite (Fin n) k).mem_toFinset.mpr hp) hi⟩

theorem separatedTests_move_fixed (hu : Tendsto u (I : Filter ℕ) atTop)
    (hb : ∀ᶠ a in (I : Filter ℕ), M.SeparatedTests (Z a) (u a) ((u a:ℝ)^c) (b a))
    (hj : ∀ᶠ a in (I : Filter ℕ), M.rep (b a) j ≠ 0)
    (hy : ∀ᶠ a in (I : Filter ℕ), y a ∈ (Z a : Set X) ∧ M.rep (y a) j ≠ 0)
    (he : ∀ i, Negligible I u c (fun a => M.chart j (b a) i - M.chart j (y a) i)) (k : ℕ) :
    ∀ᶠ a in (I : Filter ℕ), M.SeparatedTests (Z a) k ((u a:ℝ)^(c+1)) (y a) := by
  have hu' : 0 ≤ (c:ℝ) ∧ Tendsto u (I : Filter ℕ) atTop := ⟨Nat.cast_nonneg _,hu⟩
  have hm (i) : Moderate I u c (fun a => M.chart j (b a) i) := by
    intro t ht
    filter_upwards [hb,hj,(lowHeight_X hu j).eventually_tests,hu.eventually (eventually_ge_atTop 1)]
      with a ha hj hx hu
    refine (ha.chart_bound hj hx i).trans (Real.exp_le_exp.mpr ?_)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hu) ht.le
  have h := (baseSamples_of_separated hu hb hj).move hu' le_rfl hm hy he
  refine h.fixed_separation hu (fun i => ?_) k
  simpa only [sub_sub_cancel] using (hm i).sub hu' (he i).moderate

end
end ZilberPink.Coordinates.ProjectiveModel
