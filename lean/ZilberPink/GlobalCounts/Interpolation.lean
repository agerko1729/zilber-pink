import ZilberPink.GlobalCounts.Elimination

/-!
# Polynomial cuts from approximate analytic expansions

The determinant method tolerates an error smaller than a sufficiently
high reciprocal power of the height. After eliminating the independent
depths, approximate the remaining parameters by functions constant on
each fiber. The resulting interpolation bound depends on the reduced
number of free coordinates.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set IncidenceCount MvPolynomial
open scoped Topology
open private multi_budget multi_threshold BoundedRatios.columns from ZilberPink.CompactCounts.Interpolation
noncomputable section

variable {n : ℕ}

/-- The column degree and the tolerance exponent can both be chosen before
the analytic functions. The error from clearing one column is absorbed
at the same order as the Taylor remainder. -/
theorem multi_cut_approx {d p : ℕ} (N m : ℕ) (J : Finset (Fin n)) (hJ : d < J.card) :
    ∃ L K : ℕ, ∀ g : Column J L → Fin N → Vec p × Vec d → ℂ,
      (∀ a j, AnalyticAt ℂ (g a j) 0) → ∀ W : ℝ, ∃ U ∈ 𝓝 (0 : Vec p × Vec d),
      ∃ B : ℝ, ∀ H ≥ B, ∀ (I : Type) [Fintype I] (x : Vec p)
        (t : I → Vec d) (v : I → Vec n) (b : I → Vec N),
        (∀ i, (x,t i) ∈ U) → (∀ i j, ‖t i - t j‖ ≤ 1/H) → (∀ i, ‖b i‖ ≤ W) →
        (∀ i, BoundedRatios (v i) (H^m)) →
        (∀ a i, ‖eval (v i) (column a) - ∑ j, b i j * g a j (x,t i)‖ ≤ (1/H)^K) →
        Dependent v (n*L) J := by
  classical
  obtain ⟨L,hL⟩ := multi_budget N m J.card d hJ
  let D := m * (L*J.card)
  let K := 3*D+1
  let A := Column J L
  have hh : 2 * (N * K^d) ≤ Fintype.card A := by rwa [column_card]
  have ha : 0 < Fintype.card A := by rw [column_card]; positivity
  refine ⟨L,K,fun g hg W => ?_⟩
  obtain ⟨U,hU,C,hC,h⟩ := multi_taylor K hg
  obtain ⟨B,hB⟩ := multi_threshold (Fintype.card A) D 1 (1+|W| *C) zero_le_one (by positivity)
  refine ⟨U,hU,B,?_⟩
  intro H hH I _ x t v b hu ht hb hv he
  obtain ⟨h₁,hδ,hδ',hs⟩ := hB H hH
  have hX : 1 ≤ H^D := one_le_pow₀ h₁
  have hc (i) := BoundedRatios.columns (hv i) J L
  simp only [←pow_mul] at hc
  choose c hc₀ hc' M hM hb' using hc
  let w := fun i => c i • b i
  have hw i : ‖w i‖ ≤ H^D * |W| := by
    rw [show ‖w i‖ = _ from norm_smul (c i) (b i)]
    exact mul_le_mul (hc' i) ((hb i).trans (le_abs_self _)) (norm_nonneg _) (zero_le_one.trans hX)
  obtain ⟨P,hp,he'⟩ := h I x t w _ _ hu ht hw
  have herror (a : A) i : ‖(M i a : ℂ) - P a i‖ ≤ H^D * 1 * (1+|W| *C) * (1/H)^K := by
    let y := ∑ j, b i j * g a j (x,t i)
    have h₁' : ‖(M i a : ℂ) - c i * y‖ ≤ H^D * (1/H)^K := by
      rw [hM,←mul_sub,norm_mul]
      exact mul_le_mul (hc' i) (he a i) (norm_nonneg _) (zero_le_one.trans hX)
    have h₂ : ‖c i * y - P a i‖ ≤ H^D * |W| * C * (1/H)^K := by
      simpa only [w,y,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,mul_assoc] using he' a i
    calc
      _ ≤ ‖(M i a : ℂ) - c i * y‖ + ‖c i * y - P a i‖ := by
        simpa only [dist_eq_norm] using dist_triangle (M i a : ℂ) (c i * y) (P a i)
      _ ≤ _ := (add_le_add h₁' h₂).trans_eq (by ring)
  have hn := dependent_of_approx (fun a i => M i a) P ha hX hδ hδ' (fun a i => hb' i a)
    herror hp hh hs
  apply dependent_of_columns
  obtain ⟨u,hu,hu'⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine Fintype.not_linearIndependent_iff.mpr ⟨u,?_,hu'⟩
  funext i
  apply mul_left_cancel₀ (hc₀ i)
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_zero,hM,
    Finset.mul_sum,mul_left_comm (c i)] using congrFun hu i

end
end ZilberPink.Coordinates.HorizontalDimension

namespace ZilberPink.Coordinates.Depth
open Filter Set
open scoped Topology
noncomputable section
variable {I A : Type} {s : Sample I A} {h p n d : ℕ} (P : Scales s h) {a : I → Vec p}

theorem Scales.approx (ha : P.Carries a) (ht : Tendsto a s.L (𝓝 0)) :
    ∃ b : A → Vec p, Tendsto (b ∘ s.a) s.L (𝓝 0) ∧
      ∀ K : ℕ, ∀ᶠ i in (s.L : Filter I), ‖a i - b (s.a i)‖ ≤ (1/s.r i)^K := by
  have h (j) : ∃ b : A → ℂ, Tendsto (b ∘ s.a) s.L (𝓝 0) ∧ s.Flat (fun i => a i j - b (s.a i)) := by
    obtain ⟨ν,hν⟩ := ha j
    have ht' := tendsto_pi_nhds.mp ht j
    by_cases hn : ν = 0
    · obtain ⟨c,hc⟩ := hν
      have he : (fun i => a i j) =ᶠ[(s.L : Filter I)] c ∘ s.a := by
        filter_upwards [hc] with i hi
        simpa [hn,monomial] using hi
      refine ⟨c,ht'.congr' he,fun K => ?_⟩
      filter_upwards [he, s.growth.eventually (eventually_ge_atTop 1)] with i hi hr
      change a i j = c (s.a i) at hi
      rw [hi,sub_self,norm_zero]
      positivity
    exact ⟨fun _ => 0,tendsto_const_nhds,by simpa only [sub_zero] using (P.flat hν hn ht').1⟩
  choose b hb he using h
  refine ⟨fun a j => b j a, tendsto_pi_nhds.mpr hb,fun K => ?_⟩
  filter_upwards [eventually_all.mpr (fun j => he j K),s.growth.eventually (eventually_ge_atTop 1)] with i hi hr
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr hi

variable {x : I → Vec n}

/-- Analyticity gives a joint Lipschitz estimate in the parameters,
free coordinates and weights on a neighborhood of their common limit. -/
theorem Expansion.approx (T : Expansion s.L x a d) {u : I → Vec p} (hu : Tendsto u s.L (𝓝 0))
    (ha : ∀ L : ℕ, ∀ᶠ i in (s.L : Filter I), ‖a i-u i‖ ≤ (1/s.r i)^L)
    (F : Vec n → ℂ) (hF : AnalyticAt ℂ F 0) :
    ∃ G : Vec p × Vec d → Vec T.N, AnalyticAt ℂ G 0 ∧ ∀ L : ℕ, ∀ᶠ i in (s.L : Filter I),
      ‖F (x i) - ∑ j, T.weight i j * G (u i,T.free i) j‖ ≤ (1/s.r i)^L := by
  obtain ⟨G,hG,h⟩ := T.eqn F hF
  let f (z : (Vec p × Vec d) × Vec T.N) := ∑ j, z.2 j * G z.1 j
  have hf : AnalyticAt ℂ f (0,T.value) := Finset.analyticAt_fun_sum _ fun j _ =>
    (analyticAt_pi_iff.mp analyticAt_snd j).mul ((analyticAt_pi_iff.mp hG j).comp_of_eq analyticAt_fst rfl)
  obtain ⟨K,U,hU,hK⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith
  have h₁ := ((T.ha.prodMk_nhds T.hx).prodMk_nhds T.hw).eventually hU
  have h₂ := ((hu.prodMk_nhds T.hx).prodMk_nhds T.hw).eventually hU
  refine ⟨G,hG,fun L => ?_⟩
  filter_upwards [h,h₁,h₂,ha (L+1),s.growth.eventually (eventually_ge_atTop (max 1 (K:ℝ)))]
    with i he h₁ h₂ ha hr
  have hp : 0 < s.r i := zero_lt_one.trans_le ((le_max_left ..).trans hr)
  have hb := hK.dist_le_mul _ h₁ _ h₂
  simp only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at hb
  rw [dist_eq_norm,dist_eq_norm] at hb
  rw [he]
  refine hb.trans ((mul_le_mul ((le_max_right ..).trans hr) ha (norm_nonneg _) hp.le).trans_eq ?_)
  rw [pow_succ',← mul_assoc,one_div,mul_inv_cancel₀ hp.ne',one_mul]

end
end ZilberPink.Coordinates.Depth

namespace ZilberPink.Coordinates.HorizontalDimension.MultiLog
open Set Filter Module IncidenceCount Weierstrass
open scoped Topology
open private grid_cover from ZilberPink.CompactCounts.Interpolation
noncomputable section
variable {I A₀ : Type} {p n d h s D : ℕ} {x : I → Vec n}
  {f : Vec n → Vec s} {σ : Depth.Sample I A₀} {b : I → Vec p}

theorem expansion_cover (P : Depth.Scales σ h) (T : Depth.Expansion σ.L x b d)
    (hP : P.Carries b) (hf : AnalyticAt ℂ f 0) (hlt : d < D) (m : ℕ) :
    ∃ U ∈ (σ.L : Filter I), ∃ b : ℕ, ∃ B : ℝ, ∀ H ≥ B, ∀ E : Finset I,
      (∀ i ∈ E, i ∈ U) → (∀ i ∈ E, ∀ j ∈ E, σ.a i = σ.a j) → (∀ i ∈ E, σ.r i = H) →
      (∀ i ∈ E, BoundedRatios (f (x i)) (H^m)) →
      ∃ F : Finset (Finset I), (∀ A ∈ F, A ⊆ E) ∧ (∀ i ∈ E, ∃ A ∈ F, i ∈ A) ∧
        (F.card : ℝ) ≤ H^(4*D+4) ∧ ∀ A ∈ F, ∀ J : Finset (Fin s), D ≤ J.card →
          Dependent (fun t : A => f (x t.val)) b J := by
  classical
  let l := (σ.L : Filter I)
  let a := σ.a
  let r := σ.r
  let M := T.N
  let v := T.free
  have hv := T.hx
  let A := T.weight
  let W := ‖T.value‖+1
  have hA : ∀ᶠ i in l, ‖A i‖ ≤ W :=
    (T.hw.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le
  obtain ⟨c,hu,ha⟩ := P.approx hP T.ha
  let u i := c (a i)
  have cut (J : Finset (Fin s)) (hJ : D ≤ J.card) :
      ∃ U ∈ l, ∃ b : ℕ, ∃ B : ℝ, ∀ H ≥ B, ∀ E : Finset I,
        (∀ i ∈ E, i ∈ U) → (∀ i ∈ E, ∀ j ∈ E, a i = a j) → (∀ i ∈ E, r i = H) →
        (∀ i ∈ E, ∀ j ∈ E, ‖v i - v j‖ ≤ 1/H) → (∀ i ∈ E, BoundedRatios (f (x i)) (H^m)) →
        Dependent (fun j : E => f (x j.val)) b J := by
    obtain ⟨L,K,hL⟩ := multi_cut_approx (p:=p) M m J (hlt.trans_le hJ)
    let F (j : Column J L) (y : Vec n) := MvPolynomial.eval (f y) (column j)
    have hF j : AnalyticAt ℂ (F j) 0 :=
      AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp hf) (column j)
    choose g hg h' using fun j => T.approx hu ha (F j) (hF j)
    obtain ⟨U,hU,B,hB⟩ := hL (fun e j y => g e y j) (fun e => analyticAt_pi_iff.mp (hg e)) W
    have h₁ := (hu.prodMk_nhds hv).eventually hU
    have h₂ := eventually_all.mpr (fun j => h' j K)
    refine ⟨_,h₁.and (hA.and h₂),s*L,B,fun H hH E hE ha hr hv hb => ?_⟩
    obtain ⟨y,hy⟩ : ∃ y, ∀ i ∈ E, u i = y := by
      rcases E.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
      · exact ⟨0,by simp⟩
      exact ⟨u i,fun j hj => by unfold u; rw [ha j hj i hi]⟩
    refine hB H hH E y (fun i => v i.val) _ (fun i => A i.val) ?_
      (fun i j => hv i i.property j j.property) (fun i => (hE i i.property).2.1)
      (fun i => hb i i.property) ?_
    · intro i
      rw [←hy i i.property]
      exact (hE i i.property).1
    intro j i
    rw [←hy i i.property,←hr i i.property]
    exact (hE i i.property).2.2 j
  let Z := {J : Finset (Fin s) // D ≤ J.card}
  choose V hV D B h using fun J : Z => cut J.val J.property
  obtain ⟨b,hb⟩ := (finite_range D).bddAbove
  obtain ⟨C,hC⟩ := (finite_range B).bddAbove
  have hsmall := hv.eventually (Metric.ball_mem_nhds 0 zero_lt_one)
  refine ⟨_,hsmall.and (eventually_all.mpr hV),b,max 8 C,fun H hH E hE ha hr hf => ?_⟩
  have h₁ := (le_max_left 8 C).trans hH
  obtain ⟨F,hF,hcover,hcard,hdiam⟩ := grid_cover E v
    (fun i hi => (mem_ball_zero_iff.mp (hE i hi).1).le) h₁
  refine ⟨F,hF,hcover,hcard.trans (pow_le_pow_right₀ (by linarith) (by omega)), ?_⟩
  intro A hA J hJ
  let j : Z := ⟨J,hJ⟩
  have hB := (hC (mem_range_self j)).trans ((le_max_right 8 C).trans hH)
  have he := hF A hA
  obtain ⟨P,hn,hdeg,hv,hp⟩ := h j H hB A (fun i hi => (hE i (he hi)).2 j)
    (fun i hi k hk => ha i (he hi) k (he hk)) (fun i hi => hr i (he hi)) (hdiam A hA)
    (fun i hi => hf i (he hi))
  exact ⟨P,hn,hdeg.trans (hb (mem_range_self j)),hv,hp⟩

/-- Either one integer combination of depths stays in logarithmically
many strips on each fiber, or interpolation saves k free coordinates. -/
theorem depth_or_cover {I : Type} {p n k s q : ℕ} {L : Ultrafilter I}
    {a : I → Vec p} {x : I → Vec n} {S : Set (Vec p × Vec n)}
    {w : Vec n → Vec s} {t : Vec n → Vec k} {r : I → ℝ}
    (T : Weierstrass.Sheets L a x S) (hx : Tendsto x L (𝓝 0))
    (hw : AnalyticAt ℂ w 0) (ht : AnalyticAt ℂ t 0) (hr : Tendsto r L atTop)
    (hd : T.d < q+k) (m : ℕ) :
    (∃ (c : Fin k → ℤ) (v : Vec p → ℝ) (D : ℝ), c ≠ 0 ∧ 0 ≤ D ∧
      ∀ᶠ i in (L : Filter I), |(∑ j, (c j : ℝ)*Real.log ‖t (x i) j‖) - v (a i)| ≤ D * Real.log (r i)) ∨
    (0 < q ∧
    ∃ U ∈ (L : Filter I), ∃ b : ℕ, ∃ B : ℝ, ∀ H ≥ B, ∀ E : Finset I,
      (∀ i ∈ E, i ∈ U) → (∀ i ∈ E, ∀ j ∈ E, a i = a j) → (∀ i ∈ E, r i = H) →
      (∀ i ∈ E, BoundedRatios (w (x i)) (H^m)) →
      ∃ F : Finset (Finset I), (∀ A ∈ F, A ⊆ E) ∧ (∀ i ∈ E, ∃ A ∈ F, i ∈ A) ∧
        (F.card : ℝ) ≤ H^(4*q+4) ∧ ∀ A ∈ F, ∀ J : Finset (Fin s), q ≤ J.card →
          Dependent (fun t : A => w (x t.val)) b J) := by
  let σ : Depth.Sample I (Vec p) := ⟨L,a,r,hr⟩
  by_cases hi : LinearIndependent ℚ (fun j => σ.val (fun i => t (x i) j))
  swap
  · exact .inl (σ.resonance (t := t ∘ x) hi)
  obtain ⟨E⟩ := Depth.Expansion.sheets T hx
  obtain ⟨u,d,b,P,h,⟨T'⟩,hb⟩ := Depth.eliminate (s := σ) hx ht E hi le_rfl
  exact .inr ⟨by omega,expansion_cover P T' hb hw (by omega) m⟩

end
end ZilberPink.Coordinates.HorizontalDimension.MultiLog
