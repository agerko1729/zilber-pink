import ZilberPink.OrbitProfiles

/-!
# Holomorphic sums over a varying finite multiset

Bounded mixed moments determine holomorphic sums of arbitrary
germs. Separating polynomials vanish on the other clusters of
sheets. Division on the chosen cluster then reduces the sum to
the moment calculation. Repetitions are counted with multiplicity.
-/

namespace ZilberPink.ComplexGerms

open Coordinates Weierstrass Filter
open scoped Topology

variable {I : Type} [Fintype I] {k d : ℕ} {x : Vec k} {X : I → Vec k → Vec d}

namespace OrbitSymmetric

variable (hm : BoundedMoments X x) (hX : ∀ i, ContinuousAt (X i) x) (y : Vec d)
include hm hX

private theorem separate_sheet (i : I) :
    ∃ F : Vec k × Vec d → ℂ, AnalyticAt ℂ F (x, y) ∧ F (x, y) ≠ 0 ∧
      (fun u t => F (t, X u t)) ∈ profiles X x ∧
      (X i x ≠ y → ∀ᶠ t in 𝓝 x, F (t, X i t) = 0) := by
  by_cases h : X i x = y
  · exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, (profiles X x).one_mem, fun h' => (h' h).elim⟩
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ X i x j := by
    by_contra! he
    exact h (funext he).symm
  let z := X i x j
  obtain ⟨m, c, hc, hc₀, he⟩ := hm.exists_axis hX j z
  let F := fun p : Vec k × Vec d => monic (c p.1) (p.2 j - z)
  refine ⟨F, ?_, ?_, ?_, fun _ => he i rfl⟩
  · have hv : AnalyticAt ℂ (fun p : Vec k × Vec d => p.2 j - z) (x, y) :=
      (analyticAt_pi_iff.mp analyticAt_snd j).sub analyticAt_const
    refine (Finset.analyticAt_fun_sum _ fun l _ => ?_).add (hv.pow _)
    exact ((analyticAt_pi_iff.mp hc l).comp_of_eq analyticAt_fst rfl).fun_mul (hv.pow _)
  · simp only [F, hc₀, monic_zero]
    exact pow_ne_zero _ (sub_ne_zero.mpr hj)
  · have hv : (fun i t => X i t j - z) ∈ profiles X x :=
      (profiles X x).sub_mem (coordinate_mem _) (scalar_mem analyticAt_const)
    have hL : (fun i t => lower (c t) (X i t j - z)) ∈ profiles X x :=
      lower_mem (fun l => scalar_mem (analyticAt_pi_iff.mp hc l)) hv
    exact (profiles X x).add_mem hL ((profiles X x).pow_mem hv m)

private theorem separate_cluster :
    ∃ F : Vec k × Vec d → ℂ, AnalyticAt ℂ F (x, y) ∧ F (x, y) ≠ 0 ∧
      (fun i t => F (t, X i t)) ∈ profiles X x ∧
      ∀ i, X i x ≠ y → ∀ᶠ t in 𝓝 x, F (t, X i t) = 0 := by
  choose f ha hn hm' he using separate_sheet hm hX y
  let F := fun t => ∏ i, f i t
  refine ⟨F, Finset.analyticAt_fun_prod _ fun i _ => ha i,
    Finset.prod_ne_zero_iff.mpr (fun i _ => hn i), ?_, ?_⟩
  · have h : (fun i t => F (t, X i t)) = ∏ j, fun i t => f j (t, X i t) := by
      funext i t
      simp only [F, Finset.prod_apply]
    rw [h]
    exact (profiles X x).prod_mem fun i _ => hm' i
  · intro i hi
    exact (he i hi).mono fun _ h => Finset.prod_eq_zero (Finset.mem_univ i) h

end OrbitSymmetric

open OrbitSymmetric

variable (hX : ∀ i, ContinuousAt (X i) x) (hm : BoundedMoments X x)
include hX hm

theorem analyticAt_parametric_orbitCluster (y : Vec d) {f : Vec k × Vec d → ℂ}
    (hf : AnalyticAt ℂ f (x, y)) :
    AnalyticAt ℂ (fun t => ∑ i ∈ Finset.univ.filter (fun i => X i x = y), f (t, X i t)) x := by
  classical
  obtain ⟨F, ha, hn, hp, hz⟩ := separate_cluster hm hX y
  obtain ⟨g, hg, he⟩ := hm.exists_profile hX y id (hf.div ha hn)
  have h := hm.analytic_sum ((profiles X x).mul_mem hg hp)
  apply h.congr
  have hval (i : I) : ∀ᶠ t in 𝓝 x, (if X i x = y then f (t, X i t) else 0) = g i t * F (t, X i t) := by
    by_cases hi : X i x = y
    · have ht : Tendsto (fun t => (t, X i t)) (𝓝 x) (𝓝 (x, y)) := by
        rw [← hi]
        exact (continuousAt_id.prodMk (hX i)).tendsto
      filter_upwards [he i hi, ht.eventually (ha.continuousAt.eventually_ne hn)] with t ht hn
      change g i t = f (t, X i t) / F (t, X i t) at ht
      rw [if_pos hi, ht, div_mul_cancel₀ _ hn]
    · filter_upwards [hz i hi] with t ht
      rw [if_neg hi, ht, mul_zero]
  filter_upwards [eventually_all.mpr hval] with t ht
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => (ht i).symm

/-- Any one cluster can be evaluated at a function holomorphic
only at the central point of that cluster. -/
theorem analyticAt_orbitCluster (y : Vec d) {f : Vec d → ℂ} (hf : AnalyticAt ℂ f y) :
    AnalyticAt ℂ (fun t => ∑ i ∈ Finset.univ.filter (fun i => X i x = y), f (X i t)) x :=
  analyticAt_parametric_orbitCluster hX hm y (hf.comp_of_eq analyticAt_snd rfl)

theorem analyticAt_parametric_orbitSum {f : Vec k × Vec d → ℂ}
    (hf : ∀ i, AnalyticAt ℂ f (x, X i x)) :
    AnalyticAt ℂ (fun t => ∑ i, f (t, X i t)) x := by
  classical
  let A := Finset.univ.image (fun i => X i x)
  have he (t : Vec k) : (∑ i, f (t, X i t)) = ∑ y ∈ A, ∑ i ∈ Finset.univ.filter (fun i => X i x = y), f (t, X i t) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : X i x ∈ A := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    simp [hi]
  simp_rw [he]
  refine Finset.analyticAt_fun_sum _ fun y hy => ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  exact analyticAt_parametric_orbitCluster hX hm _ (hf i)

/-- Exponents from zero through the number of sheets in each
coordinate suffice. The individual sheets only have to be
continuous at the given parameter. -/
theorem analyticAt_orbitSum {f : Vec d → ℂ}
    (hf : ∀ i, AnalyticAt ℂ f (X i x)) : AnalyticAt ℂ (fun t => ∑ i, f (X i t)) x :=
  analyticAt_parametric_orbitSum hX hm (f := f ∘ Prod.snd) fun i => (hf i).comp_of_eq analyticAt_snd rfl

/-- If the germ has the same value on the sheets of one
nonempty cluster, that common value is holomorphic. -/
theorem analyticAt_of_orbitCluster (i : I) {f : Vec d → ℂ} {g : Vec k → ℂ}
    (hf : AnalyticAt ℂ f (X i x))
    (he : ∀ j, X j x = X i x → ∀ᶠ t in 𝓝 x, f (X j t) = g t) : AnalyticAt ℂ g x := by
  classical
  let S := Finset.univ.filter (fun j => X j x = X i x)
  have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hn : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i, hi⟩).ne'
  have hS : ∀ᶠ t in 𝓝 x, ∀ j ∈ S, f (X j t) = g t := by
    exact (eventually_all_finset S).mpr fun j hj => he j (Finset.mem_filter.mp hj).2
  have ha := (analyticAt_orbitCluster hX hm (X i x) hf).div_const (c := (S.card : ℂ))
  apply ha.congr
  filter_upwards [hS] with t ht
  change (∑ j ∈ S, f (X j t)) / (S.card : ℂ) = g t
  rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hn]

end ZilberPink.ComplexGerms
