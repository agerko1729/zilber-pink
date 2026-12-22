import ZilberPink.AAFEnd
import ZilberPink.ACQDisk
import ZilberPink.BoundaryCount.Functions
import ZilberPink.HiggsGermMarking

/-!
# A coherent marking and its metric at the puncture

After the finite power substitution, use the same flat marking
for the flag and for the second endomorphism variation. A change
of reference point keeps this marking flat.
-/

namespace ZilberPink.Coordinates.SectorPlot

open Filter Set Energy.Hermitian EndCover
open scoped Topology
noncomputable section

def disk (p : ℂ) (r : ℝ) (n : ℕ) (t : ℂ) := powerDisk p r n (parameter t)

variable {p : ℂ} {r R : ℝ} {n : ℕ}

theorem disk_mem (hr : 0 < r) (hR : r < R) (t : ℂ) (ht : t ∈ half 0) :
    disk p r n t ∈ finiteEnd p R := by
  have hh : ‖parameter t‖ ≤ 1 := by
    rw [parameter,Complex.norm_exp,Real.exp_le_one_iff,Complex.neg_re]
    exact neg_nonpos.mpr ht.le
  change 0 < ‖disk p r n t - p‖ ∧ ‖disk p r n t - p‖ < R
  have he : ‖disk p r n t - p‖ = r * ‖parameter t‖^n := by
    simp [disk,powerDisk,norm_pow,Real.norm_eq_abs,abs_of_pos hr]
  rw [he]
  exact ⟨mul_pos hr (pow_pos (norm_pos_iff.mpr (Complex.exp_ne_zero _)) _),
    (mul_le_of_le_one_right hr.le (pow_le_one₀ (norm_nonneg _) hh)).trans_lt hR⟩

theorem analytic_disk (p : ℂ) (r : ℝ) (n : ℕ) (t : ℂ) : AnalyticAt ℂ (disk p r n) t :=
  (analytic_powerDisk _ _ _ _).comp (analytic_parameter t)

theorem disk_open (hr : 0 < r) (hn : 0 < n) (t : ℂ) :
    map (disk p r n) (𝓝 t) = 𝓝 (disk p r n t) := by
  have h := (((((Complex.hasStrictDerivAt_exp (-t)).comp t (hasStrictDerivAt_id t).neg).pow n).const_mul
    ((r:ℂ)*Complex.I)).const_add p)
  refine h.map_nhds_eq ?_
  apply mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') Complex.I_ne_zero)
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ (Complex.exp_ne_zero _)))
    (mul_ne_zero (Complex.exp_ne_zero _) (neg_ne_zero.mpr one_ne_zero))

/-- Plain nonconstancy suffices on a connected punctured disk. -/
theorem frequent_of_nonconstant {X : Type} [TopologicalSpace X] {M : ProjectiveModel X n}
    {f : ℂ → X} (hf : ∀ t ∈ finiteEnd p R, M.HolomorphicCurveAt f t)
    (hn : ∃ u ∈ finiteEnd p R, ∃ v ∈ finiteEnd p R, f u ≠ f v) {t : ℂ} (ht : t ∈ finiteEnd p R) :
    ∃ᶠ u in 𝓝 t, f u ≠ f t := by
  by_contra! h
  let U := finiteEnd p R
  let P := fun u : U => ∀ᶠ v in 𝓝 (u:ℂ), f v = f t
  have hp : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq P).mpr fun u => ?_
    obtain ⟨j,hj,ha⟩ := hf u u.property
    obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp (hj.and ha.eventually_analyticAt)
    let B := Metric.ball (u:ℂ) ε
    have hu : (u:ℂ) ∈ B := Metric.mem_ball_self he
    have h₁ (v : U) (hv : (v:ℂ) ∈ B) : P v ↔ ∀ x ∈ B, f x = f t := by
      refine ⟨fun hh x hx => ?_,fun hh => (Metric.isOpen_ball.eventually_mem hv).mono hh⟩
      have hd : M.rep (f t) j ≠ 0 := by rw [←hh.self_of_nhds]; exact (hε hv).1
      let F := fun z => M.chart j (f z) - M.chart j (f t)
      have hg : AnalyticOnNhd ℂ F B := fun z hz => (hε hz).2.sub analyticAt_const
      have hF : F =ᶠ[𝓝 (v:ℂ)] 0 := hh.mono fun z hz => by simp [F,hz]
      exact M.eq_of_chart_eq (hε hx).1 hd (sub_eq_zero.mp
        (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected hv hF hx))
    filter_upwards [continuous_subtype_val.continuousAt.eventually (Metric.isOpen_ball.eventually_mem hu)]
      with v hv
    exact propext ((h₁ v hv).trans (h₁ u hu).symm)
  letI : PathConnectedSpace U := (EndAngle.finite_geometry p (lt_trans ht.1 ht.2)).connected
  have he (u) (hu : u ∈ U) : f u = f t := by
    have hv : P ⟨u,hu⟩ := (hp.apply_eq_of_preconnectedSpace ⟨t,ht⟩ ⟨u,hu⟩) ▸ h
    exact hv.self_of_nhds
  obtain ⟨u,hu,v,hv,hn⟩ := hn
  exact hn ((he u hu).trans (he v hv).symm)

theorem frequent_of_finite {X : Type} {f : ℂ → X}
    (hf : ∀ x, {t ∈ finiteEnd p R | f t = x}.Finite) {t : ℂ} (ht : t ∈ finiteEnd p R) :
    ∃ᶠ u in 𝓝 t, f u ≠ f t := by
  have hs : ({u ∈ finiteEnd p R | f u = f t} \ {t}).Finite :=
    (hf (f t)).subset (fun _ h => h.1)
  have h : ∀ᶠ u in 𝓝 t, u ∉ {u ∈ finiteEnd p R | f u = f t} \ {t} :=
    hs.isClosed.isOpen_compl.eventually_mem (by simp)
  have ho : IsOpen (finiteEnd p R) := (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  have hh : ∀ᶠ u in 𝓝[≠] t, f u ≠ f t := by
    filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds,
      (ho.eventually_mem ht).filter_mono nhdsWithin_le_nhds] with u hn hu hi he
    exact hu ⟨⟨hi,he⟩,hn⟩
  exact hh.frequently.filter_mono nhdsWithin_le_nhds

end
end ZilberPink.Coordinates.SectorPlot

namespace ZilberPink.Coordinates.Variation

open SectorPlot Filter Set Energy.Hermitian EndCover HodgeMinors PuncturedLine
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} (V : Variation M d)
    {g : ℂ → X} {x : X} {A : ℂ → RationalChange d} {c : ℂ}

theorem FlatAt.comp {V : Variation M d} {f : ℂ → ℂ} (h : V.FlatAt x g A (f c))
    (hf : ContinuousAt f c) : V.FlatAt x (g ∘ f) (A ∘ f) c :=
  ⟨h.1,hf.eventually h.2⟩

theorem FlatAt.steps {V : Variation M d} (h : V.FlatAt (g c) g A c) (hc : A c = 1) :
    ∀ᶠ t in 𝓝 c, ∀ i, step V.label (V.flatFrame g A t) i = step V.label (V.H (g c) (g t)) i := by
  filter_upwards [h.2] with t ht i
  obtain ⟨ht,he⟩ := ht
  rw [flatFrame,he,hc,one_mul]
  exact (columnSpace_mul ..).trans (V.transition_step ht (V.covers _) i)

/-- The growth estimate and the flag use exactly the same paths. -/
theorem flat_diagonal (hf : ∀ t ∈ half 0, M.HolomorphicCurveAt g t)
    (ha : ∀ t ∈ half 0, V.FlatAt x g A t) :
    let W := V.endomorphisms.endomorphisms
    ∃ C N : ℕ, ∀ t : ℂ, 1 ≤ t.re → ∃ γ : Path (M.point (g t)) (M.point x),
      (V.transportedFrame γ).val = V.flatFrame g A t ∧
      ∀ i, (weilForm W.weight W.label (W.Q x) (W.transportedFrame γ).val i i).re ≤
        (C:ℝ) * (1+‖t‖)^N := by
  let ρ := fun z : ℂ => -Complex.I * z
  let H := V.flatFrame g A ∘ ρ
  have h (z : ℂ) (hz : z ∈ upper) : HorizontalAt V.weight V.label (V.Q x) H z := by
    have ht : ρ z ∈ half 0 := by simpa [half,ρ,Complex.mul_re] using (show 0 < z.im from hz)
    exact horizontal_comp (V.horizontalAt_of_flatAt (ha _ ht) (hf _ ht))
      (analyticAt_const.fun_mul analyticAt_id)
  obtain ⟨C,N,hC⟩ := halfplane_diagonal (HiggsGerm.horizontal_end (HiggsGerm.horizontal_end h))
  refine ⟨C,N,fun t ht => ?_⟩
  obtain ⟨γ,hγ⟩ := (ha t (zero_lt_one.trans_le ht)).1
  have he : (V.transportedFrame γ).val = V.flatFrame g A t := by
    change (V.transportChange γ).l * _ = _
    rw [hγ]
    rfl
  refine ⟨γ,he,fun i => ?_⟩
  have hv := hC (Complex.I*t) (by simpa [Complex.mul_im] using ht) i
  have eq : ρ (Complex.I*t) = t := by simp [ρ,←mul_assoc]
  simp only [Function.comp_apply,H,eq,norm_mul,Complex.norm_I,one_mul] at hv
  rw [V.endomorphisms.endFrame_eq,V.endFrame_eq,he]
  exact hv

variable {p : ℂ} {r R : ℝ} {f : ℂ → X}

private theorem halfplane_frame {k : ℝ} {m : ℕ} {N : Mat d} {H : ℂ → Mat d}
    (h : Halfplane V.weight V.label (V.Q x) H k m N) :
    ∃ b : ℝ, 0 ≤ b ∧ ∃ F : ℂ → Mat d, (∀ i j, Expression b (fun t => F t i j)) ∧
      ∀ t ∈ half b, (F t).det ≠ 0 ∧
        ∀ i, step V.label (F t) i = step V.label (H (logParameter k m (-t))) i := by
  obtain ⟨A,ha,_,he⟩ := h.extension
  let D := fun t u => phase N (turn⁻¹*u) * A t
  have hn : IsNilpotent (turn⁻¹ • N) := by
    obtain ⟨j,hj⟩ := h.nilp
    exact ⟨j,by rw [smul_pow,hj,smul_zero]⟩
  have hp : LogPolynomial.Frame (fun _ u => phase N (turn⁻¹*u)) := by
    have hh (t : ℂ) : phase N (turn⁻¹*t) = NormedSpace.exp (t • (turn⁻¹ • N)) := by
      rw [phase,smul_smul,mul_comm]
    simp only [hh]
    exact LogPolynomial.Frame.exp_nilpotent hn
  have hD : LogPolynomial.Frame D := hp.mul (LogPolynomial.Frame.analytic
    (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha i) j))
  let F := fun t => D (parameter t) t
  obtain ⟨b,hb⟩ := expressions (fun ij : Fin d × Fin d => hD ij.1 ij.2)
  obtain ⟨l,hl⟩ := eventually_parameter (he.and eventually_disk)
  refine ⟨max 0 (max b l),le_max_left _ _,F,fun i j => ?_,fun t ht => ?_⟩
  · exact ⟨fun t ht => (hb (i,j)).analytic t ((le_max_left b l).trans_lt ((le_max_right _ _).trans_lt ht)),
      (hb (i,j)).form⟩
  let u := parameter t
  let z := -(turn⁻¹*t)
  have hz : turn*z = -t := by rw [show z = -(turn⁻¹*t) from rfl,mul_neg,mul_inv_cancel_left₀ turn_ne]
  obtain ⟨⟨hd,hs⟩,hu,hu'⟩ := hl t ((le_max_right b l).trans_lt ((le_max_right _ _).trans_lt ht))
  have he' : phase N z * H (logParameter k m (-t)) = phase N (logCoord u) * diskFrame H k m u := by
    simpa only [normalized,hz] using h.every_branch (z:=z) hu hu'.le (by rw [hz];rfl)
  have h₁ : F t = phase N (-z) * A u := by simp only [F,D,u,z,neg_neg]
  refine ⟨by rw [h₁,Matrix.det_mul];exact mul_ne_zero (phase_det _ _) hd,fun i => ?_⟩
  have h₂ : step V.label (A u) i = step V.label (phase N z * H (logParameter k m (-t))) i := by
    rw [he']
    have hv := step_mul_congr (phase N (logCoord u)) (hs i)
    rw [←mul_assoc,←phase_add,add_neg_cancel,phase,zero_smul,NormedSpace.exp_zero,one_mul] at hv
    exact hv
  have h₃ := step_mul_congr (phase N (-z)) h₂
  rwa [←h₁,←mul_assoc,phase_neg_mul,one_mul] at h₃

/-- A single analytic flag frame works for every lift of the
logarithm. The transports vary flatly on the right half-plane. -/
theorem coherent_disk (hf : ∀ t ∈ finiteEnd p R, M.HolomorphicCurveAt f t)
    (hr : 0 < r) (hr' : r < R) :
    ∃ m : ℕ, 0 < m ∧ ∃ (b : ℝ) (x : X) (A : ℂ → RationalChange d) (F : ℂ → Mat d),
      let g := f ∘ disk p r m
      0 ≤ b ∧ (∀ t ∈ half 0, V.FlatAt x g A t) ∧ (∀ i j, Expression b (fun t => F t i j)) ∧
      ∀ t ∈ half b, (F t).det ≠ 0 ∧ ∀ i, step V.label (F t) i = step V.label (V.flatFrame g A t) i := by
  let x := f (around p r 0)
  obtain ⟨m,N,k,A,hm,_,_,hA,h⟩ := V.exists_halfplane_twist hf hr hr' (Path.refl (M.point x))
  let s := fun t : ℂ => logParameter k m (-t)
  let g := f ∘ disk p r m
  have he : (f ∘ param p r k) ∘ s = g := by
    funext t
    simp only [s,Function.comp_apply,param_logParameter p r h.pos.ne']
    rfl
  have ht (t : ℂ) (ht : t ∈ half 0) : s t ∈ upper := by
    apply logParameter_mem h.pos
    rw [Complex.norm_exp,Real.exp_le_one_iff,Complex.neg_re]
    exact neg_nonpos.mpr ht.le
  have hs (t : ℂ) : ContinuousAt s t := ((analytic_logParameter k m _).comp analyticAt_id.neg).continuousAt
  obtain ⟨b,hb,F,hF,hF'⟩ := V.halfplane_frame h
  refine ⟨m,hm,b,x,A ∘ s,F,hb,fun t hu => ?_,hF,fun t hu => ?_⟩
  · have hv := (hA _ (ht t hu)).comp (hs t)
    rwa [he] at hv
  have he' : V.flatFrame (f ∘ param p r k) A (s t) = V.flatFrame g (A ∘ s) t := by
    rw [←he]
    rfl
  exact ⟨(hF' t hu).1,fun i => ((hF' t hu).2 i).trans (congrArg (fun X => step V.label X i) he')⟩

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates.Variation

open Filter Matrix NormedSpace HodgeMinors WeightEstimate Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} (V : Variation M d)
    {p : ℂ} {r R : ℝ} {f : ℂ → X} {x : X} {T : RationalChange d}

open SectorPlot

/-- The normalized lift and the logarithmic chart come from one
coherent marking. Keep this additional compatibility in the
construction of `holomorphicDisk_gradedLift`. -/
theorem holomorphicDisk_coherentLift (hf : ∀ t ∈ finiteEnd p R, M.HolomorphicCurveAt f t)
    (hr : 0 < r) (hr' : r < R) (γ : Path (M.point (f (around p r 0))) (M.point x)) :
    ∃ D : V.LogDisk p r f x (V.transportChange
      ((γ.symm.trans (ProjectiveModel.holomorphicTurn hf hr hr')).trans γ)),
        ∃ (H : ℂ → Mat d) (A : ℂ → RationalChange d), D.Lift H ∧
        ∀ t ∈ half 0, V.FlatAt x (f ∘ disk p r D.m) A t ∧
          V.flatFrame (f ∘ disk p r D.m) A t = H (-(turn⁻¹*t)) := by
  obtain ⟨m,N,k,A,hm,hN,hrat,hA,h⟩ := V.exists_halfplane_twist hf hr hr' γ
  let H := V.flatFrame (f ∘ param p r k) A
  obtain ⟨F,hF,h₀,hf'⟩ := h.extension
  obtain ⟨C,b,hC,hb⟩ := h.diagonal
  have ht : ∀ᶠ t in 𝓝[≠] (0:ℂ), let y := f (powerDisk p r m t)
      ∃ δ : Path (M.point y) (M.point x), (V.transportChange δ).l * V.H y y = diskFrame H k m t := by
    filter_upwards [eventually_disk] with t ht'
    let z := logParameter k m (Complex.log t)
    let y := f (powerDisk p r m t)
    have hz : z ∈ upper := logParameter_mem h.pos m (by rw [Complex.exp_log ht'.1]; exact ht'.2.le)
    have he : (f ∘ param p r k) z = y := by
      simp only [Function.comp_apply,z,param_logParameter p r h.pos.ne',Complex.exp_log ht'.1,y]
    have hs := (hA z hz).1
    rw [he] at hs
    obtain ⟨δ,hδ⟩ := hs
    refine ⟨δ,?_⟩
    change _ = (A z).l * V.H ((f ∘ param p r k) z) ((f ∘ param p r k) z)
    rw [hδ,he]
  have he (z : ℂ) : phase (-N) z = phase N (-z) := by simp [phase]
  let D : V.LogDisk p r f x (V.transportChange
      ((γ.symm.trans (ProjectiveModel.holomorphicTurn hf hr hr')).trans γ)) :=
    ⟨m,hm,-N,h.nilp.neg,fun σ => by rw [map_neg,hrat],by simpa only [neg_neg] using hN,
      F,hF,h₀,C,b,hC,by
        filter_upwards [hf',hb,ht] with t hft hb ht
        obtain ⟨δ,hδ⟩ := ht
        refine ⟨hft.1,δ,⟨V.transportChange_integral δ,V.transportChange_isometry δ,fun i => ?_⟩,?_⟩
        · rw [he,hft.2 i,← hδ]
          exact (columnSpace_mul ..).symm
        rw [hδ]
        exact hb⟩
  let s := fun t : ℂ => logParameter k m (-t)
  have hparam : (f ∘ param p r k) ∘ s = f ∘ disk p r D.m := by
    funext t
    simp only [s,Function.comp_apply,param_logParameter p r h.pos.ne']
    rfl
  have hflat (t : ℂ) (ht : t ∈ half 0) : V.FlatAt x (f ∘ disk p r D.m) (A ∘ s) t ∧
      V.flatFrame (f ∘ disk p r D.m) (A ∘ s) t = normalized H k m (-(turn⁻¹*t)) := by
    have hzs : s t ∈ upper := by
      apply logParameter_mem h.pos
      rw [Complex.norm_exp,Real.exp_le_one_iff,Complex.neg_re]
      exact neg_nonpos.mpr ht.le
    rw [←hparam]
    refine ⟨(hA _ hzs).comp ((analytic_logParameter k m _).comp analyticAt_id.neg).continuousAt,?_⟩
    rw [normalized,mul_neg,mul_inv_cancel_left₀ turn_ne]
    rfl
  refine ⟨D,normalized H k m,A ∘ s,⟨h.normalized_shift (hrat (starRingAut (R := ℂ))),?_,?_⟩,hflat⟩
  · filter_upwards [hf',eventually_disk] with t hft ht z hz i
    change step _ (phase (-N) z * F t) i = _
    have hs : ∀ (T B : Mat d), step V.label (T*B) i = T.mulVec '' step V.label B i :=
      fun T B => columnSpace_mul ..
    have ha : step V.label (F t) i = step V.label (phase N z * normalized H k m z) i := by
      rw [h.every_branch ht.1 ht.2.le hz,hs,← hft.2 i,← hs,← mul_assoc,← phase_add,add_neg_cancel,
        phase,zero_smul,exp_zero,one_mul]
    rw [he,hs,ha,← hs,← mul_assoc,phase_neg_mul,one_mul]
  filter_upwards [ht] with t ht
  rwa [normalized_logCoord]

end
end ZilberPink.Coordinates.Variation
