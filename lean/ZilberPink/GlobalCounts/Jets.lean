import ZilberPink.GlobalCounts.Scales
import ZilberPink.GlobalCounts.WeightedTaylor

/-!
# Normalization of analytic fiber jets

For an observable whose depth lies outside the span of the parameter
scales, divide the generating fiber jets by a dominant homogeneous term.
The resulting parameter list still uses the same scales. The central
fiber of the normalized observable is a nonzero analytic germ.
-/

namespace ZilberPink.Coordinates.Depth.Scales
open Set Filter Weierstrass Weierstrass.FiberJets
open private tendsto_append from ZilberPink.CompactCounts.Parametrization
open scoped Topology
noncomputable section
variable {I A : Type} {s : Sample I A} {h n p d : ℕ} (P : Scales s h)

/-- Divide by a largest term. Only terms of the same weight can have a
nonzero limiting ratio. -/
private theorem dominant {Z : Type} [Fintype Z] {f : Z → I → ℂ} {w : Z → Weight h}
    (hw : ∀ j, P.Term (f j) (w j)) (hf : ∀ᶠ i in (s.L : Filter I), ∃ j, f j i ≠ 0) :
    ∃ z : Z, ∃ a : Z → ℂ, (∀ᶠ i in (s.L : Filter I), f z i ≠ 0) ∧ a z = 1 ∧
      (∀ j, w j ≠ w z → a j = 0) ∧ ∀ j, Tendsto (fun i => f j i / f z i) s.L (𝓝 (a j)) := by
  classical
  have hb : ∀ᶠ i in (s.L : Filter I), ∃ z, f z i ≠ 0 ∧ ∀ j, ‖f j i‖ ≤ ‖f z i‖ := by
    filter_upwards [hf] with i hi
    obtain ⟨j,hj⟩ := hi
    obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ (fun j => ‖f j i‖) ⟨j,Finset.mem_univ j⟩
    exact ⟨z,norm_pos_iff.mp ((norm_pos_iff.mpr hj).trans_le (hz _ (Finset.mem_univ _))),
      fun j => hz _ (Finset.mem_univ j)⟩
  obtain ⟨z,hz⟩ := Ultrafilter.eventually_exists_iff.mp hb
  let q (j : Z) (i : I) := f j i / f z i
  have hc (j : Z) : ∃ a : ℂ, Tendsto (q j) s.L (𝓝 a) := by
    have he : (s.L.map (q j) : Filter ℂ) ≤ 𝓟 (Metric.closedBall 0 1) := by
      refine le_principal_iff.mpr (hz.mono fun i hi => mem_closedBall_zero_iff.mpr ?_)
      rw [show q j i = f j i / f z i from rfl,norm_div,div_le_one (norm_pos_iff.mpr hi.1)]
      exact hi.2 j
    obtain ⟨a,_,ha⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds (s.L.map (q j)) he
    exact ⟨a,ha⟩
  choose a ha using hc
  have he : q z =ᶠ[(s.L : Filter I)] fun _ => 1 := hz.mono fun _ hi => div_self hi.1
  exact ⟨z,a,hz.mono fun _ hi => hi.1,tendsto_nhds_unique ((ha z).congr' he) tendsto_const_nhds,
    fun j hj => (P.flat (P.div (hw j) (hw z)) (sub_ne_zero.mpr hj) (ha j)).2,ha⟩

variable {b : I → Vec p}

private theorem ratios (hb : Tendsto b s.L (𝓝 0)) (hc : P.Carries b)
    {f : Fin d → Vec p → ℂ} (hf : ∀ j, AnalyticAt ℂ (f j) 0)
    (hn : ∀ᶠ i in (s.L : Filter I), ∃ j, f j (b i) ≠ 0) :
    ∃ (k : ℕ) (c : I → Vec k) (g : Fin d → Vec (p+k) → ℂ) (t : I → ℂ),
      Tendsto c s.L (𝓝 0) ∧ P.Carries c ∧ (∀ j, AnalyticAt ℂ (g j) 0) ∧
      (∃ j, g j 0 ≠ 0) ∧ s.val t ∈ P.space ∧ ∀ᶠ i in (s.L : Filter I), t i ≠ 0 ∧
        ∀ j, g j (Fin.append (b i) (c i)) = (t i)⁻¹ * f j (b i) := by
  classical
  choose w hw using hc
  choose S J B hB hscale hdecomp using fun j => WeightedTaylor.decompose w (hf j)
  let Z := Σ j : Fin d, ↥(S j)
  let t (z : Z) := J z.1 z.2 ∘ b
  let ν (z : Z) := z.2.val
  have ht (z : Z) : P.Term (t z) (ν z) :=
    P.homogeneous hb hw univ_mem (fun x _ y _ a he => hscale z.1 z.2 a x y he)
  have he : ∀ᶠ i in (s.L : Filter I), ∀ j, f j (b i) =
      ∑ v : S j, B j v (b i) * t ⟨j,v⟩ i := by
    filter_upwards [hb.eventually (eventually_all.mpr hdecomp)] with i hi j
    rw [hi j,← Finset.sum_coe_sort (s := S j)]
    rfl
  have hne : ∀ᶠ i in (s.L : Filter I), ∃ z, t z i ≠ 0 := by
    filter_upwards [he,hn] with i hi hj
    obtain ⟨j,hj⟩ := hj
    by_contra! hz
    exact hj (by simp [hi,hz])
  obtain ⟨z,a,hz,ha,ha',hl⟩ := P.dominant ht hne
  let k := Fintype.card Z
  let e := Fintype.equivFin Z
  let c (i : I) : Vec k := fun l => t (e.symm l) i / t z i - a (e.symm l)
  have hc : Tendsto c s.L (𝓝 0) := tendsto_pi_nhds.mpr fun i => by
    simpa only [sub_self,Pi.zero_apply] using (hl (e.symm i)).sub_const (a (e.symm i))
  have hcar : P.Carries c := fun i => ⟨_,P.center (P.div (ht (e.symm i)) (ht z)) (hl (e.symm i))⟩
  let g (j : Fin d) (x : Vec (p+k)) := ∑ v : S j,
    B j v (x ∘ Fin.castAdd k) * (x (Fin.natAdd p (e ⟨j,v⟩)) + a ⟨j,v⟩)
  have hg j : AnalyticAt ℂ (g j) 0 := by
    have hπ : AnalyticAt ℂ (fun x : Vec (p+k) => x ∘ Fin.castAdd k) 0 :=
      analyticAt_pi_iff.mpr fun l => analyticAt_pi_iff.mp analyticAt_id _
    exact Finset.analyticAt_fun_sum _ fun v _ => ((hB j v).2.1.comp_of_eq hπ rfl).mul
      ((analyticAt_pi_iff.mp analyticAt_id _).add analyticAt_const)
  have hg₀ : ∃ j, g j 0 ≠ 0 := by
    obtain ⟨j,v⟩ := z
    refine ⟨j,?_⟩
    unfold g
    rw [Finset.sum_eq_single v]
    · change B j v 0 * (0 + a ⟨j,v⟩) ≠ 0
      rw [(hB j v).2.2,ha,zero_add,mul_one]
      exact one_ne_zero
    · intro u _ hu
      rw [ha' ⟨j,u⟩ (fun he => hu (Subtype.ext he)),Pi.zero_apply,add_zero,mul_zero]
    simp
  refine ⟨k,c,g,t z,hc,hcar,hg,hg₀,P.mem (ht z),?_⟩
  filter_upwards [he,hz] with i hi hn
  refine ⟨hn,fun j => ?_⟩
  have hπ : Fin.append (b i) (c i) ∘ Fin.castAdd k = b i := funext fun _ => Fin.append_left ..
  rw [hi j,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hπ]
  simp only [Fin.append_right,c,Equiv.symm_apply_apply,sub_add_cancel,div_eq_mul_inv]
  ring

/-- At samples of new logarithmic depth, normalize the generating fiber jets
without losing that depth or introducing new scales in the parameters. -/
theorem normalize {u : I → Vec n} (hb : Tendsto b s.L (𝓝 0)) (hu : Tendsto u s.L (𝓝 0))
    (hP : P.Carries b) {F : Vec p × Vec n → ℂ} (hF : AnalyticAt ℂ F 0)
    (hn : s.val (fun i => F (b i,u i)) ∉ P.space) :
    ∃ (p' : ℕ) (b' : I → Vec p') (G : Vec p' × Vec n → ℂ),
      Tendsto b' s.L (𝓝 0) ∧ P.Carries b' ∧ AnalyticAt ℂ G 0 ∧
      (¬ ∀ᶠ z in 𝓝 0, G (0,z) = 0) ∧ s.val (fun i => G (b' i,u i)) ∉ P.space := by
  obtain ⟨d,l,B,hB,he⟩ := finite_generation (f := fun _ : Fin 1 => F) (fun _ => hF)
  let f j := value F (l j)
  have h : ∀ᶠ y in 𝓝 (0 : Vec p × Vec n), F y = ∑ j, B j y * f j y.1 := he.mono fun _ hy => hy 0
  have hne := s.val_nonzero (fun he => hn (he.symm ▸ P.space.zero_mem))
  have hnu : ∀ᶠ i in (s.L : Filter I), ∃ j, f j (b i) ≠ 0 := by
    filter_upwards [(hb.prodMk_nhds hu).eventually h,hne] with i hi hn
    by_contra! hz
    exact hn (by simp [hi,hz])
  obtain ⟨k,c,g,t,hc,hc',hg,⟨j,hj⟩,ht,he⟩ :=
    P.ratios hb hP (fun j => analytic_value hF (l j)) hnu
  let b' i := Fin.append (b i) (c i)
  have hb' : Tendsto b' s.L (𝓝 0) := tendsto_append hb hc
  have hcar : P.Carries b' := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [b',Fin.append_left] using hP i
    · simpa only [b',Fin.append_right] using hc' i
  let π (y : Vec (p+k) × Vec n) := (y.1 ∘ Fin.castAdd k,y.2)
  let G (y : Vec (p+k) × Vec n) := ∑ j, B j (π y) * g j y.1
  have hπ : AnalyticAt ℂ π 0 :=
    (analyticAt_pi_iff.mpr (fun j => analyticAt_pi_iff.mp analyticAt_fst (Fin.castAdd k j))).prod analyticAt_snd
  have hG : AnalyticAt ℂ G 0 := Finset.analyticAt_fun_sum _ fun j _ =>
    ((hB j).comp_of_eq hπ rfl).mul ((hg j).comp_of_eq analyticAt_fst rfl)
  have hm : ∀ᶠ i in (s.L : Filter I), ∀ x, F (b i,x) = ∑ j, B j (b i,x) * f j (b i) →
      G (b' i,x) = (t i)⁻¹ * F (b i,x) := by
    filter_upwards [he] with i hi x hx
    have hu : π (b' i,x) = (b i,x) := Prod.ext (funext fun _ => Fin.append_left ..) rfl
    unfold G
    rw [hx,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hu,show g a (b' i) = (t i)⁻¹ * f a (b i) from hi.2 a]
    exact mul_left_comm ..
  have hjet : value G (l j) ∘ b' =ᶠ[(s.L : Filter I)] g j ∘ b' := by
    filter_upwards [hm,he,hb.eventually (germ_slices h),hb.eventually (germ_slices hF.eventually_analyticAt)]
      with i hi he heq hfx
    have hmul := heq.mono fun x hx => hi x hx
    have hF' : AnalyticAt ℂ (fun x => F (b i,x)) 0 :=
      hfx.self_of_nhds.comp (analyticAt_const.prod analyticAt_id)
    exact (((Wronskian.jet_congr (ω := 0) (η := 0) hmul (fun _ => .rfl) (l j)).eq_of_nhds).trans
      (Wronskian.jet_const (t i)⁻¹ hF' (Wronskian.regular_zero _) (l j)).eq_of_nhds).trans (he.2 j).symm
  refine ⟨p+k,b',G,hb',hcar,hG,?_,?_⟩
  · intro hz
    have he := tendsto_nhds_unique (((analytic_value hG (l j)).continuousAt.tendsto.comp hb').congr' hjet)
      ((hg j).continuousAt.tendsto.comp hb')
    exact hj (he.symm.trans (value_eq_zero hz _))
  have heq : (fun i => F (b i,u i)) =ᶠ[(s.L : Filter I)] fun i => t i * G (b' i,u i) := by
    filter_upwards [hm,he,(hb.prodMk_nhds hu).eventually h] with i hi he h
    rw [hi _ h,mul_inv_cancel_left₀ he.1]
  have hng : ∀ᶠ i in (s.L : Filter I), G (b' i,u i) ≠ 0 := by
    filter_upwards [hne,heq] with i hi he
    exact right_ne_zero_of_mul (he.symm.trans_ne hi)
  have hv := (s.val_congr heq).trans (s.val_mul (he.mono fun _ hi => hi.1) hng)
  exact fun h => hn (hv.symm ▸ P.space.add_mem ht h)

end
end ZilberPink.Coordinates.Depth.Scales
