import ZilberPink.ProperProjection

/-!
# Approaching a finite fiber outside a hypersurface

A small radial segment enters a prescribed polynomial open,
remaining in a chosen neighborhood. Disjoint open sets separate
each point of a finite fiber from all the others.
-/

namespace ZilberPink.PrimeChart

open Coordinates Filter Set
open scoped Topology

variable {d n : ℕ}

theorem exists_radial_path (t : Vec d) {p : Pol d} (hp : p ≠ 0) {U : Set (Vec d)} (hu : U ∈ 𝓝 t) :
    ∃ h : ℝ → Vec d, Continuous h ∧ h 0 = t ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, h s ∈ U ∧ MvPolynomial.eval (h s) p ≠ 0 := by
  obtain ⟨v, hv⟩ := (frequently_eval_ne hp t).exists
  let L := fun z : ℂ => t + z • (v - t)
  have hL : AnalyticOnNhd ℂ L univ := fun _ _ => analyticAt_const.fun_add (analyticAt_id.smul analyticAt_const)
  have h₀ : L 0 = t := by simp [L]
  have h₁ : L 1 = v := by simp [L]
  have ha : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (L z) p) univ := fun z hz =>
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (hL z hz)) p
  have hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), MvPolynomial.eval (L z) p ≠ 0 := by
    by_contra! h
    have he := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ 0) h
    exact hv (h₁ ▸ he (mem_univ 1))
  have hc : Continuous L := continuous_iff_continuousAt.mpr (fun z => (hL z (mem_univ z)).continuousAt)
  have hU : ∀ᶠ z in 𝓝 (0 : ℂ), L z ∈ U := (hc.tendsto 0).eventually (h₀.symm ▸ hu)
  obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.mp (hU.and (eventually_nhdsWithin_iff.mp hn))
  let a := fun s : ℝ => ε / 2 * s
  let h := fun s => L (a s : ℂ)
  refine ⟨h, hc.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)), ?_, ?_⟩
  · simp [h, a, h₀]
  intro s hs
  have hp : 0 < a s := mul_pos (half_pos he) hs.1
  have hlt : a s < ε := lt_of_le_of_lt (mul_le_of_le_one_right (half_pos he).le hs.2) (half_lt_self he)
  have hm : (a s : ℂ) ∈ Metric.ball 0 ε := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] using hlt
  exact ⟨(hb hm).1, (hb hm).2 (Complex.ofReal_ne_zero.mpr hp.ne')⟩

variable (P : Spec n) [Algebra (Pol d) (Coord P)] [Algebra.IsIntegral (Pol d) (Coord P)]

theorem exists_separating_opens (t : Vec d) (x : Vec n) {W : Set (Vec n)} (hw : W ∈ 𝓝 x) :
    ∃ U V : Set (Vec n), IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ x ∈ U ∧ U ⊆ W ∧
      ∀ g : Coord P →ₐ[ℂ] ℂ, Above g t → g ∘ coords P = x ∨ g ∘ coords P ∈ V := by
  let f := fun i => (minpoly (Pol d) (coords P i)).map (MvPolynomial.eval t)
  let A := fun i => {y : ℂ | (f i).IsRoot y}
  have hA (i) : (A i).Finite :=
    Polynomial.finite_setOf_isRoot ((minpoly.monic (Algebra.IsIntegral.isIntegral (coords P i))).map _).ne_zero
  let S := univ.pi A
  have hS : S.Finite := Set.Finite.pi hA
  have hd : Disjoint {x} (S \ {x}) := disjoint_left.mpr fun _ h h' => h'.2 h
  obtain ⟨U, V, hu, hv, hu', hv', hdis⟩ :=
    normal_separation isClosed_singleton (hS.subset diff_subset).isClosed hd
  refine ⟨U ∩ interior W, V, hu.inter isOpen_interior, hv, hdis.mono_left inter_subset_left,
    ⟨hu' (mem_singleton x), mem_interior_iff_mem_nhds.mpr hw⟩, inter_subset_right.trans interior_subset,
    fun g hg => ?_⟩
  by_cases he : g ∘ coords P = x
  · exact Or.inl he
  right
  refine hv' ⟨?_, he⟩
  intro i _
  change ((minpoly (Pol d) (coords P i)).map (MvPolynomial.eval t)).eval (g (coords P i)) = 0
  rw [← Polynomial.eval₂_eq_eval_map]
  exact hg.root _

end ZilberPink.PrimeChart
