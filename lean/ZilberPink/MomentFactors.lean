import ZilberPink.MomentAlgebra

/-!
# Holomorphic factorization through moments

The parameter may lie in an arbitrary topological space. If
bounded mixed moments factor through holomorphic germs on a
finite coordinate space, the same holds for common holomorphic
values on any cluster of sheets.
-/

namespace ZilberPink.ComplexGerms.MomentAlgebra

open Coordinates Weierstrass Filter
open scoped Topology

variable {I Y : Type} [Fintype I] [TopologicalSpace Y] {k d : ℕ}
    {x : Y} {X : I → Y → Vec d} {p : Y → Vec k}

/-- Functions represented near the point by ambient holomorphic
germs in the prescribed coordinates. -/
def factors (p : Y → Vec k) (x : Y) : Subalgebra ℂ (Y → ℂ) where
  carrier := {v | ∃ f, AnalyticAt ℂ f (p x) ∧ f ∘ p =ᶠ[𝓝 x] v}
  zero_mem' := ⟨fun _ => 0, analyticAt_const, .of_forall fun _ => rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, .of_forall fun _ => rfl⟩
  algebraMap_mem' z := ⟨fun _ => z, analyticAt_const, .of_forall fun _ => rfl⟩
  add_mem' ha hb := by
    obtain ⟨f, hf, he⟩ := ha
    obtain ⟨g, hg, he'⟩ := hb
    exact ⟨_, hf.add hg, he.add he'⟩
  mul_mem' ha hb := by
    obtain ⟨f, hf, he⟩ := ha
    obtain ⟨g, hg, he'⟩ := hb
    exact ⟨_, hf.mul hg, he.mul he'⟩

private theorem scalar_lift {f : Vec k → ℂ} (hf : AnalyticAt ℂ f (p x)) :
    (fun _ : I => f ∘ p) ∈ profiles X (factors p x) :=
  scalar_mem ⟨f, hf, .of_forall fun _ => rfl⟩

variable (hm : Moments X (factors p x)) (hp : ContinuousAt p x) (hX : ∀ i, ContinuousAt (X i) x)

include hm hp hX in
private theorem exists_axis (j : Fin d) (z : ℂ) :
    ∃ (m : ℕ) (c : Vec k → Vec m), AnalyticAt ℂ c (p x) ∧ c (p x) = 0 ∧
      ∀ i, X i x j = z → ∀ᶠ t in 𝓝 x, monic (c (p t)) (X i t j - z) = 0 := by
  let N := Fintype.card I
  have h (l : Fin N) : ∃ a : Vec k → ℂ, AnalyticAt ℂ a (p x) ∧
      ∀ᶠ t in 𝓝 x, a (p t) = sym (fun i => -X i t j) (l.val + 1) := hm.coeff_mem j _ l.isLt
  choose a ha he using h
  let f := fun u : Vec k × ℂ => u.2 ^ N + ∑ l : Fin N, a l u.1 * u.2 ^ (N - (l.val + 1))
  have hf (w : ℂ) : AnalyticAt ℂ f (p x, w) := (analyticAt_snd.pow _).add
    (Finset.analyticAt_fun_sum _ fun l _ => ((ha l).comp_of_eq analyticAt_fst rfl).fun_mul (analyticAt_snd.pow _))
  have heq : ∀ᶠ t in 𝓝 x, ∀ w, f (p t, w) = ∏ i, (w - X i t j) := by
    filter_upwards [eventually_all.mpr he] with t ht w
    rw [characteristic, ← Fin.sum_univ_eq_sum_range]
    simp only [f, ht, N]
  have hn : analyticOrderAt (fun w : ℂ => f (p x, z + w)) 0 ≠ ⊤ := by
    intro hh
    have h : AnalyticOnNhd ℂ (fun w : ℂ => f (p x, z + w)) Set.univ :=
      fun w _ => (hf (z + w)).comp_of_eq (analyticAt_const.prod (analyticAt_const.add analyticAt_id)) rfl
    have hz := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 (fun w => h w (Set.mem_univ _))).mp hh
    obtain ⟨u, hu⟩ := (Set.finite_range (fun i => X i x j)).exists_notMem
    have he := congrFun hz (u - z)
    simp only [add_sub_cancel, Pi.zero_apply, heq.self_of_nhds] at he
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp he
    exact hu ⟨i, (sub_eq_zero.mp hi).symm⟩
  obtain ⟨m, c, hc, h₀, he⟩ := prepare_at (hf z) hn
  refine ⟨m, c, hc, h₀, fun i hi => ?_⟩
  have ht : Tendsto (fun t => (p t, X i t j)) (𝓝 x) (𝓝 (p x, z)) := by
    rw [← hi]
    exact (hp.prodMk ((continuous_apply j).continuousAt.comp (hX i))).tendsto
  filter_upwards [ht.eventually he, heq] with t h he
  exact h.mp ((he _).trans (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)))

private theorem remainder {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {x : E} {z : ℂ} {m : ℕ} {c : E → Vec m} (hc : AnalyticAt ℂ c x) (h₀ : c x = 0)
    {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f (x, z)) :
    ∃ R : E → Vec m, AnalyticAt ℂ R x ∧
      ∀ᶠ t in 𝓝 x, ∀ w, monic (c t) (w - z) = 0 → f (t, w) = lower (R t) (w - z) := by
  let e := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  have hC : AnalyticAt ℂ (c ∘ e.symm) (e x) := hc.comp_of_eq (e.symm.analyticAt _) (e.symm_apply_apply _)
  have hA : AnalyticAt ℂ (fun t : Vec (Module.finrank ℂ E) × ℂ => (e.symm t.1, t.2)) (e x, z) :=
    ((e.symm.analyticAt _).comp analyticAt_fst).prod analyticAt_snd
  obtain ⟨r, hr, he⟩ := remainder_at hC (by simpa only [Function.comp_apply, e.symm_apply_apply] using h₀)
    (hf.comp_of_eq hA (by simp))
  refine ⟨r ∘ e, hr.comp (e.analyticAt _), ?_⟩
  filter_upwards [(e.continuous.tendsto x).eventually he] with t ht w hw
  simp only [Function.comp_apply, e.symm_apply_apply] at ht
  simpa only [add_sub_cancel, Function.comp_apply] using ht (w - z) hw

include hm hp hX

private theorem exists_profile (y : Vec d) {n : ℕ} (j : Fin n → Fin d) {F : Vec k × Vec n → ℂ}
    (hF : AnalyticAt ℂ F (p x, y ∘ j)) :
    ∃ f ∈ profiles X (factors p x), ∀ i, X i x = y → ∀ᶠ t in 𝓝 x, f i t = F (p t, X i t ∘ j) := by
  induction n with
  | zero =>
    have ha : AnalyticAt ℂ (fun t => F (t, y ∘ j)) (p x) := hF.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    exact ⟨_, scalar_lift ha, fun i _ => Eventually.of_forall fun t =>
      congrArg (fun v => F (p t, v)) (Subsingleton.elim _ _)⟩
  | succ n ih =>
    let u := Fin.tail j
    let z := y (j 0)
    obtain ⟨m, c, hc, h₀, he⟩ := exists_axis hm hp hX (j 0) z
    let P := (p x, y ∘ u)
    let T := fun v : (Vec k × Vec n) × ℂ => (v.1.1, (Fin.cons v.2 v.1.2 : Vec (n + 1)))
    have hT : AnalyticAt ℂ T (P, z) := by
      refine (analyticAt_fst.comp analyticAt_fst).prod (AnalyticAt.pi (Fin.cases analyticAt_snd ?_))
      intro l
      exact analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_fst) l
    have hj (v : Vec d) : Fin.cons (v (j 0)) (v ∘ u) = v ∘ j := Fin.cons_self_tail (v ∘ j)
    have hP : T (P, z) = (p x, y ∘ j) := congrArg (p x, ·) (hj y)
    have hC : AnalyticAt ℂ (fun v : Vec k × Vec n => c v.1) P := hc.comp_of_eq analyticAt_fst rfl
    obtain ⟨r, hr, heq⟩ := remainder hC h₀ (hF.comp_of_eq hT hP)
    choose g hg he' using fun l => ih u (analyticAt_pi_iff.mp hr l)
    have hv : (fun i t => X i t (j 0) - z) ∈ profiles X (factors p x) :=
      (profiles X (factors p x)).sub_mem (coordinate_mem _) (scalar_mem (constant_mem _ _))
    refine ⟨_, lower_mem hg hv, fun i hi => ?_⟩
    have ht : Tendsto (fun t => (p t, X i t ∘ u)) (𝓝 x) (𝓝 P) := by
      have h : ContinuousAt (fun t => (p t, X i t ∘ u)) x :=
        hp.prodMk (continuousAt_pi.mpr fun l => (continuous_apply (u l)).continuousAt.comp (hX i))
      simpa only [hi] using h.tendsto
    filter_upwards [ht.eventually heq, he i (congrFun hi (j 0)), eventually_all.mpr (fun l => he' l i hi)]
      with t h₁ h₂ h₃
    have h : F (p t, Fin.cons (X i t (j 0)) (X i t ∘ u)) = lower (r (p t, X i t ∘ u)) (X i t (j 0) - z) :=
      h₁ _ h₂
    rw [hj] at h
    exact (congrArg (fun c => lower c (X i t (j 0) - z)) (funext h₃)).trans h.symm

variable (y : Vec d)

private theorem separate_sheet (i : I) :
    ∃ F : Vec k × Vec d → ℂ, AnalyticAt ℂ F (p x, y) ∧ F (p x, y) ≠ 0 ∧
      (fun u t => F (p t, X u t)) ∈ profiles X (factors p x) ∧
      (X i x ≠ y → ∀ᶠ t in 𝓝 x, F (p t, X i t) = 0) := by
  by_cases h : X i x = y
  · exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, (profiles X (factors p x)).one_mem, fun h' => (h' h).elim⟩
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ X i x j := by
    by_contra! he
    exact h (funext he).symm
  let z := X i x j
  obtain ⟨m, c, hc, hc₀, he⟩ := exists_axis hm hp hX j z
  let F := fun p : Vec k × Vec d => monic (c p.1) (p.2 j - z)
  refine ⟨F, ?_, ?_, ?_, fun _ => he i rfl⟩
  · have hv : AnalyticAt ℂ (fun p : Vec k × Vec d => p.2 j - z) (p x, y) :=
      (analyticAt_pi_iff.mp analyticAt_snd j).sub analyticAt_const
    refine (Finset.analyticAt_fun_sum _ fun l _ => ?_).add (hv.pow _)
    exact ((analyticAt_pi_iff.mp hc l).comp_of_eq analyticAt_fst rfl).fun_mul (hv.pow _)
  · simp only [F, hc₀, monic_zero]
    exact pow_ne_zero _ (sub_ne_zero.mpr hj)
  · have hv : (fun i t => X i t j - z) ∈ profiles X (factors p x) :=
      (profiles X (factors p x)).sub_mem (coordinate_mem _) (scalar_mem (constant_mem _ _))
    have hL : (fun i t => lower (c (p t)) (X i t j - z)) ∈ profiles X (factors p x) :=
      lower_mem (fun l => scalar_lift (analyticAt_pi_iff.mp hc l)) hv
    exact (profiles X (factors p x)).add_mem hL ((profiles X (factors p x)).pow_mem hv m)

private theorem separate_cluster :
    ∃ F : Vec k × Vec d → ℂ, AnalyticAt ℂ F (p x, y) ∧ F (p x, y) ≠ 0 ∧
      (fun i t => F (p t, X i t)) ∈ profiles X (factors p x) ∧
      ∀ i, X i x ≠ y → ∀ᶠ t in 𝓝 x, F (p t, X i t) = 0 := by
  choose f ha hn hm' he using separate_sheet hm hp hX y
  let F := fun t => ∏ i, f i t
  refine ⟨F, Finset.analyticAt_fun_prod _ fun i _ => ha i,
    Finset.prod_ne_zero_iff.mpr (fun i _ => hn i), ?_, ?_⟩
  · have h : (fun i t => F (p t, X i t)) = ∏ j, fun i t => f j (p t, X i t) := by
      funext i t
      simp only [F, Finset.prod_apply]
    rw [h]
    exact (profiles X (factors p x)).prod_mem fun i _ => hm' i
  · intro i hi
    exact (he i hi).mono fun _ h => Finset.prod_eq_zero (Finset.mem_univ i) h

/-- The function is only prescribed on a subset of the
parameter space. Sheets outside the chosen cluster need
not evaluate the original germ. -/
theorem exists_factor_of_common_value (i : I) {f : Vec d → ℂ} {g : Y → ℂ} {A : Set Y}
    (hf : AnalyticAt ℂ f (X i x))
    (he : ∀ j, X j x = X i x → ∀ᶠ t in 𝓝 x, t ∈ A → f (X j t) = g t) :
    ∃ H : Vec k → ℂ, AnalyticAt ℂ H (p x) ∧ ∀ᶠ t in 𝓝 x, t ∈ A → H (p t) = g t := by
  classical
  let y := X i x
  let S := Finset.univ.filter (fun j => X j x = y)
  have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hn : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i, hi⟩).ne'
  obtain ⟨F, ha, hne, hF, hz⟩ := separate_cluster hm hp hX y
  have ha' : AnalyticAt ℂ (fun t : Vec k × Vec d => f t.2 / F t) (p x, y) :=
    (hf.comp_of_eq analyticAt_snd rfl).div ha hne
  obtain ⟨v, hv, h⟩ := exists_profile hm hp hX y id ha'
  obtain ⟨H, hH, hH'⟩ := hm.sum_mem ((profiles X (factors p x)).mul_mem hv hF)
  refine ⟨fun z => H z / S.card, hH.div_const, ?_⟩
  have hval (j : I) : ∀ᶠ t in 𝓝 x, t ∈ A →
      v j t * F (p t, X j t) = if X j x = y then g t else 0 := by
    by_cases hj : X j x = y
    · have ht : Tendsto (fun t => (p t, X j t)) (𝓝 x) (𝓝 (p x, y)) := by
        rw [← hj]
        exact (hp.prodMk (hX j)).tendsto
      filter_upwards [h j hj, ht.eventually (ha.continuousAt.eventually_ne hne), he j hj] with t ht hn hh ht'
      change v j t = f (X j t) / F (p t, X j t) at ht
      rw [if_pos hj, ht, div_mul_cancel₀ _ hn, hh ht']
    · filter_upwards [hz j hj] with t ht _
      rw [if_neg hj, ht, mul_zero]
  filter_upwards [hH', eventually_all.mpr hval] with t ht hh ht'
  change H (p t) = ∑ j, v j t * F (p t, X j t) at ht
  have hsum : H (p t) = ∑ j ∈ S, g t := by
    rw [ht, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => hh j ht'
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hn]

end ZilberPink.ComplexGerms.MomentAlgebra
