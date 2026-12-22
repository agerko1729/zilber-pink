import ZilberPink.HeckeRatio.Germs

/-!
# A Hecke correspondence approaching a finite period and a cusp

The first invariant has a pole, and the second approaches the
invariant of a finite period. A local lift at that period uses
its ramification order. A lift at the pole uses the expansion
of the discriminant in the nome.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget

open Filter Set Pole
open scoped Topology
noncomputable section

private theorem j_lift {z : ℂ} (hz : 0 < z.im) :
    ∃ (n : ℕ) (C : ℝ), 0 < n ∧ 0 < C ∧ ∀ U ∈ 𝓝 z, ∀ᶠ x in 𝓝 (Andre.j z),
      ∃ p ∈ U, 0 < p.im ∧ Andre.j p = x ∧ ‖p-z‖ ≤ 1 ∧ ‖p-z‖^n ≤ C*‖x-Andre.j z‖ := by
  have hf : AnalyticAt ℂ Andre.j z := (Delta.modular_J.analytic z hz).add analyticAt_const
  have hpos := Complex.continuous_im.continuousAt.tendsto.eventually (eventually_gt_nhds hz)
  have hn : ¬ ∀ᶠ p in 𝓝 z, Andre.j p = Andre.j z := by
    intro h
    haveI : Countable MatZ := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
    let S := range (fun A : MatZ => frac A z)
    have hS : S.Countable := countable_range _
    have hm : S ∈ 𝓝 z := by
      filter_upwards [h,hpos] with p hp hg
      obtain ⟨A,hA⟩ := (Delta.J_eq_iff hg hz).mp (add_right_cancel hp)
      exact ⟨A,hA⟩
    obtain ⟨_,hh,h'⟩ := mem_closure_iff_nhds.mp (hS.dense_compl ℂ z) S hm
    exact h' hh
  have ho := hf.eventually_constant_or_nhds_le_map_nhds.resolve_left hn
  have ha : AnalyticAt ℂ (fun p => Andre.j p-Andre.j z) z := hf.sub analyticAt_const
  obtain ⟨n,g,hg,hg₀,he⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr
    (by simpa only [sub_eq_zero] using hn)
  have hn' : 0 < n := by
    by_contra! h
    have h' := he.self_of_nhds
    simp only [sub_self,Nat.eq_zero_of_le_zero h,pow_zero,one_smul] at h'
    exact hg₀ h'.symm
  let r := ‖g z‖/2
  have hr : 0 < r := half_pos (norm_pos_iff.mpr hg₀)
  have hl := hg.continuousAt.norm.tendsto.eventually (eventually_gt_nhds (half_lt_self (norm_pos_iff.mpr hg₀)))
  refine ⟨n,r⁻¹,hn',inv_pos.mpr hr,fun U hU => ho ?_⟩
  rw [mem_map]
  filter_upwards [hU,hpos,he,hl,Metric.ball_mem_nhds z zero_lt_one] with p hp hp' he hg' hd
  refine ⟨p,hp,hp',rfl,(by rw [Metric.mem_ball,dist_eq_norm] at hd; exact hd.le),?_⟩
  rw [he,norm_smul,norm_pow,inv_mul_eq_div,le_div_iff₀ hr]
  exact mul_le_mul_of_nonneg_left hg'.le (by positivity)

private theorem cusp_chart {X W : ℂ → ℂ} {n : ℕ} {a : ℂ}
    (hx : HasPole X n a) (hw : AnalyticAt ℂ W 0) (hw₀ : W 0 = 1) :
    ∃ (K : ℝ) (Z F : ℂ → ℂ), 1 ≤ K ∧ AnalyticAt ℂ F 0 ∧ F 0 = 1 ∧
      ∀ᶠ r in edge, 1 ≤ (Z r).im ∧ Andre.j (Z r) = X r ∧
        ‖r‖^n*‖X r‖ ≤ K ∧ W r/(disc (Z r)*X r) = F r := by
  obtain ⟨hn,ha,H,hH,hH₀,hv⟩ := hx
  have hp : HasPole (fun r => X r-768) n a := by
    refine ⟨hn,ha,fun r => H r-768*r^n,hH.sub (analyticAt_const.mul (analyticAt_id.pow n)),
      by simp [hn.ne',hH₀],?_⟩
    exact hv.mono fun r h => by simp only [h,sub_mul]
  obtain ⟨L⟩ := hp.lift
  let Z := period n L.L
  let F := fun r => W r/(H r*L.D r)
  have h₀ : H 0*L.D 0 = 1 := by rw [hH₀,L.eD,mul_inv_cancel₀ ha]
  have hF : AnalyticAt ℂ F 0 := hw.div (hH.mul L.hD) (h₀.trans_ne one_ne_zero)
  let K := ‖H 0‖+1
  have hK := hH.continuousAt.norm.tendsto.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨K,Z,F,le_add_of_nonneg_left (norm_nonneg _),hF,by rw [show F 0 = W 0/(H 0*L.D 0) from rfl,h₀,hw₀,div_one],?_⟩
  filter_upwards [hv,(high hn L.hL).eventually (eventually_ge_atTop 1),
    L.J_value,L.disc_value,hK.filter_mono nhdsWithin_le_nhds] with r hv hz hj hd hK
  refine ⟨hz,(sub_eq_iff_eq_add.mp hj.symm).symm,?_,?_⟩
  · rw [hv,norm_mul,norm_pow,mul_comm] at hK
    exact hK.le
  unfold Z F
  rw [hd,hv]
  congr 1
  ring

private theorem lattice_gap {z : ℂ} (hz : 0 < z.im) (a b : ℤ) (h : (a:ℂ)*z+b ≠ 0) :
    min 1 z.im ≤ ‖(a:ℂ)*z+b‖ := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by intro hh;exact h (by simp [ha,hh])
    rw [ha,Int.cast_zero,zero_mul,zero_add,Complex.norm_intCast]
    exact (min_le_left ..).trans (by exact_mod_cast Int.one_le_abs hb)
  have hi := Complex.abs_im_le_norm ((a:ℂ)*z+b)
  simp only [Complex.add_im,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,
    zero_mul,add_zero,abs_mul,abs_of_pos hz] at hi
  have ha' : (1:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast Int.one_le_abs ha
  exact (min_le_right ..).trans ((le_mul_of_one_le_left hz.le ha').trans hi)

private theorem linear_bound {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ r in 𝓝 (0:ℂ), ‖f r-f 0‖ ≤ C*‖r‖ := by
  let C := ‖dslope f 0 0‖+1
  have h := (analytic_dslope hf).continuousAt.norm.tendsto.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨C,le_add_of_nonneg_left (norm_nonneg _),?_⟩
  filter_upwards [h] with r hr
  rw [←sub_smul_dslope f 0 r,sub_zero,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right hr.le (norm_nonneg _)

private def dual (A : MatZ) (w : ℂ) := (A 0 0:ℂ)-A 1 0*w

private theorem dual_eq {z w : ℂ} {N : ℕ} {A : MatZ} (hN : 0 < N) (hA : A.det = N)
    (hz : 0 < z.im) (hw : frac A z = w) : dual A w = (N:ℂ)/row A z 1 := by
  have hp : 0 < A.det := hA.symm ▸ Int.natCast_pos.mpr hN
  have hr : row A z 0 = w*row A z 1 := (div_eq_iff (row_ne hp hz)).mp hw
  apply (eq_div_iff (row_ne hp hz)).mpr
  have ha := congrArg (fun x : ℤ => (x:ℂ)) hA
  simp only [Matrix.det_fin_two,Int.cast_sub,Int.cast_mul,Int.cast_natCast] at ha
  unfold dual row
  unfold row at hr
  linear_combination ha + (A 1 0:ℂ)*hr

private theorem dual_le {z w : ℂ} {N : ℕ} {A : MatZ} (hN : 0 < N) (hA : A.det = N)
    (hz : 1 ≤ z.im) (hw : frac A z = w) : ‖dual A w‖ ≤ N := by
  have hp : 0 < A.det := hA.symm ▸ Int.natCast_pos.mpr hN
  have hz' := zero_lt_one.trans_le hz
  have ht := lattice_gap hz' _ _ (row_ne hp hz')
  rw [min_eq_left hz] at ht
  rw [dual_eq hN hA hz' hw,norm_div,Complex.norm_natCast]
  exact div_le_self (by positivity) ht

private theorem column_le {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ r in 𝓝 (0:ℂ), 0 < (τ+r).im ∧ ∀ {N : ℕ} {A : MatZ},
      ‖dual A (τ+r)‖ ≤ N → |(A 0 0:ℝ)| ≤ C*N ∧ |(A 1 0:ℝ)| ≤ C*N ∧
      ‖dual A (τ+r)‖ ≤ C*N ∧ ‖dual A τ‖ ≤ C*N ∧ ‖dual A (τ+r)-dual A τ‖ ≤ C*N*‖r‖ := by
  let L := (τ.im/2)⁻¹
  have hL : 0 < L := by unfold L;positivity
  let C := 1+L*(‖τ‖+1)
  have hC : 1+L ≤ C := by unfold C;nlinarith only [mul_nonneg hL.le (norm_nonneg τ)]
  have hC' : 1 ≤ C := (le_add_of_nonneg_right hL.le).trans hC
  have hcont : ContinuousAt (fun r : ℂ => (τ+r).im) 0 := by fun_prop
  have ht : ∀ᶠ r in 𝓝 (0:ℂ), τ.im/2 < (τ+r).im :=
    hcont.tendsto.eventually (eventually_gt_nhds (by rw [add_zero];exact half_lt_self hτ))
  refine ⟨C,hC',?_⟩
  filter_upwards [ht,Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with r hr hs
  have hs' : ‖r‖ ≤ 1 := (by simpa [Metric.mem_ball] using hs : ‖r‖ < 1).le
  have hw : 0 < (τ+r).im := (half_pos hτ).trans hr
  refine ⟨hw,fun {N A} hu => ?_⟩
  have hc : |(A 1 0:ℝ)| ≤ L*N := by
    rw [show L = (τ.im/2)⁻¹ from rfl,inv_mul_eq_div,le_div_iff₀ (half_pos hτ)]
    refine (mul_le_mul_of_nonneg_left hr.le (abs_nonneg _)).trans ?_
    have hh := (Complex.abs_im_le_norm (dual A (τ+r))).trans hu
    simpa only [dual,Complex.sub_im,Complex.mul_im,Complex.intCast_im,Complex.intCast_re,zero_mul,
      add_zero,zero_sub,abs_neg,abs_mul,abs_of_pos hw] using hh
  have hc' : |(A 1 0:ℝ)| ≤ C*N := hc.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have he : dual A (τ+r) - dual A τ = -(A 1 0:ℂ)*r := by unfold dual;ring
  have hh : ‖dual A τ‖ ≤ (1+L)*N := by
    rw [show dual A τ = dual A (τ+r) + (A 1 0:ℂ)*r by unfold dual;ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,Complex.norm_intCast,add_mul,one_mul]
    exact add_le_add hu ((mul_le_of_le_one_right (abs_nonneg _) hs').trans hc)
  refine ⟨?_,hc',hu.trans (le_mul_of_one_le_left (by positivity) hC'),
    hh.trans (mul_le_mul_of_nonneg_right hC (by positivity)),?_⟩
  · rw [←Complex.norm_intCast,show (A 0 0:ℂ) = dual A τ + (A 1 0:ℂ)*τ by unfold dual;ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,Complex.norm_intCast]
    exact (add_le_add hh (mul_le_mul_of_nonneg_right hc (by positivity))).trans_eq (by unfold C;ring)
  rw [he,norm_mul,norm_neg,Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_right hc' (by positivity)

private theorem error_pow {x y : ℂ} {L r : ℝ}
    (hx : ‖x‖ ≤ L) (hy : ‖y‖ ≤ L) (h : ‖x-y‖ ≤ L*r) (hr : 0 ≤ r) (n : ℕ) :
    ‖x^n-y^n‖ ≤ n*L^n*r := by
  have hL := (norm_nonneg _).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x^(n+1)-y^(n+1) = (x^n-y^n)*x+y^n*(x-y) by rw [pow_succ,pow_succ];ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul,norm_pow]
    calc
      _ ≤ (n*L^n*r)*L+L^n*(L*r) :=
        add_le_add (mul_le_mul ih hx (by positivity) (by positivity))
          (mul_le_mul (pow_le_pow_left₀ (by positivity) hy n) h (by positivity) (by positivity))
      _ = _ := by rw [Nat.cast_add,Nat.cast_one,pow_succ];ring

private theorem error_term {x y a b : ℂ} {L H r : ℝ}
    (hx : ‖x‖ ≤ L) (hy : ‖y‖ ≤ L) (h : ‖x-y‖ ≤ L*r) (hr : 0 ≤ r) (ha : ‖a-b‖ ≤ H*r) :
    ‖x^12*a-y^12*b‖ ≤ (H+12*‖b‖)*L^12*r := by
  have hp := error_pow hx hy h hr 12
  have hL := (norm_nonneg _).trans hx
  rw [show x^12*a-y^12*b=x^12*(a-b)+(x^12-y^12)*b by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,norm_pow]
  calc
    _ ≤ L^12*(H*r)+(12*L^12*r)*‖b‖ :=
      add_le_add (mul_le_mul (pow_le_pow_left₀ (by positivity) hx _) ha (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_right hp (by positivity))
    _ = _ := by ring

private theorem limits {Y F : ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im)
    (hy : AnalyticAt ℂ Y 0) (hy₀ : Y 0 = Andre.j τ) (hf : AnalyticAt ℂ F 0) (hf₀ : F 0 = 1)
    {P : ℂ → Prop} (hp : ∀ᶠ t in 𝓝 (0:ℂ), P t) :
    ∃ (H : ℝ) (m : ℕ), 1 ≤ H ∧ 0 < m ∧ ∀ᶠ r in edge, ∃ t : ℂ, P t ∧ Andre.j (τ+t) = Y r ∧
      (max ‖r‖ ‖t‖)^m ≤ H*‖r‖ ∧ ‖disc (τ+t)*F r-disc τ‖ ≤ H*max ‖r‖ ‖t‖ := by
  obtain ⟨m,A,hm,hA,ha⟩ := j_lift hτ
  obtain ⟨B,hB,hb⟩ := linear_bound hy
  obtain ⟨C,hC,hc⟩ := linear_bound hf
  have hdisc : AnalyticAt ℂ (fun t => disc (τ+t)) 0 :=
    (lift_analytic CuspForm.discriminant hτ).comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero τ)
  obtain ⟨D,hD,hd⟩ := linear_bound hdisc
  simp only [add_zero] at hd
  rw [hy₀] at hb
  rw [hf₀] at hc
  have hr : ∀ᶠ r in 𝓝 (0:ℂ), ‖F r‖ < 2 :=
    hf.continuousAt.norm.tendsto.eventually (gt_mem_nhds (by rw [hf₀,norm_one];norm_num))
  have ht : Tendsto (fun w : ℂ => w-τ) (𝓝 τ) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_id.sub_const τ : Tendsto (fun w : ℂ => w-τ) (𝓝 τ) (𝓝 (τ-τ)))
  have hv := (hy₀ ▸ hy.continuousAt.tendsto).eventually (ha _ (ht.eventually (hp.and hd)))
  let H := max 1 (max (A*B) (D*2+‖disc τ‖*C))
  have hH : 1 ≤ H := le_max_left ..
  refine ⟨H,m,hH,hm,?_⟩
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [hv,hr,hb,hc,Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with r hv hr hb hc h'
  obtain ⟨w,⟨hp,hd⟩,_,hw,_,hh⟩ := hv
  let t := w-τ
  have he : τ+t = w := add_sub_cancel _ _
  let δ := max ‖r‖ ‖t‖
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (le_max_left ..)
  refine ⟨t,hp,by rwa [he],?_,?_⟩
  · rcases le_total ‖t‖ ‖r‖ with hu|hu
    · rw [max_eq_left hu]
      have h'' : ‖r‖ ≤ 1 := (by simpa [Metric.mem_ball] using h' : ‖r‖ < 1).le
      have hv : ‖r‖^m ≤ ‖r‖ := by
        simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg r) h'' hm
      exact hv.trans (le_mul_of_one_le_left (by positivity) hH)
    rw [max_eq_right hu]
    calc
      _ ≤ A*‖Y r-Andre.j τ‖ := hh
      _ ≤ A*B*‖r‖ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hb hA.le
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) (by positivity)
  have hc' : ‖F r-1‖ ≤ C*δ := hc.trans (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity))
  have hd' : ‖disc (τ+t)-disc τ‖ ≤ D*δ := hd.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity))
  rw [show disc (τ+t)*F r-disc τ = (disc (τ+t)-disc τ)*F r+disc τ*(F r-1) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  calc
    _ ≤ (D*δ)*2+‖disc τ‖*(C*δ) := add_le_add (mul_le_mul hd' hr.le (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_left hc' (by positivity))
    _ = (D*2+‖disc τ‖*C)*δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) hδ

/-- The two lifts can be chosen so the first column is small
and the normalized Hecke multiplier approximates an explicit
multiple of the discriminant at the finite period. -/
theorem limit_approx {X Y W : ℂ → ℂ} {n : ℕ} {a τ : ℂ}
    (hx : HasPole X n a) (hy : AnalyticAt ℂ Y 0) (hy₀ : Y 0 = Andre.j τ)
    (hτ : 0 < τ.im) (hw : AnalyticAt ℂ W 0) (hw₀ : W 0 = 1) :
    ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ 0 < e ∧ ∀ᶠ r in edge,
      ∀ {N : ℕ}, 0 < N → Correspondence N (X r) (Y r) →
      ∃ (z : ℂ) (M : MatZ), 0 < z.im ∧ M.det = N ∧ Andre.j z = X r ∧ Andre.j (frac M z) = Y r ∧
        |(M 0 0:ℝ)| ≤ C*N ∧ |(M 1 0:ℝ)| ≤ C*N ∧
        ‖(N:ℂ)^12*slash M z*(W r/X r) - ((M 0 0:ℂ)-M 1 0*τ)^12*disc τ‖^e * ‖X r‖ ≤ (C*N)^(12*e) := by
  obtain ⟨K,Z,F,hK,hF,hF',hf⟩ := cusp_chart hx hw hw₀
  obtain ⟨L,hL,hl⟩ := column_le hτ
  obtain ⟨H,m,hH,hm,h⟩ := limits hτ hy hy₀ hF hF' hl
  let S := H^n*K
  have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH) hK
  let T := H+12*‖disc τ‖
  have hT : 1 ≤ T := hH.trans (le_add_of_nonneg_right (by positivity))
  let C := T*S*L
  have hC : L ≤ C := le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hT hS)
  let e := m*n
  have he : 0 < e := Nat.mul_pos hm hx.1
  refine ⟨C,e,hL.trans hC,he,?_⟩
  filter_upwards [h,hf] with r h hf
  obtain ⟨hz,hx,hr,hD⟩ := hf
  obtain ⟨t,⟨hw,hl⟩,hy,hδ,ht⟩ := h
  intro N hN hxy
  let z := Z r
  let w := τ+t
  let δ := max ‖r‖ ‖t‖
  have hd : 0 ≤ δ := (norm_nonneg _).trans (le_max_left ..)
  have hz' := zero_lt_one.trans_le hz
  rw [←hx,←hy] at hxy
  obtain ⟨M,hM,hxy⟩ := (correspondence_iff_frac hN hz' hw).mp hxy
  have hv : (N:ℂ)^12*slash M z*(W r/X r) = (dual M w)^12 * (disc w*F r) := by
    rw [dual_eq hN hM hz' hxy,←hD,slash,hxy,div_pow]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  obtain ⟨ha,hc,hp,hq,hh⟩ := hl (dual_le hN hM hz hxy)
  have hu := mul_le_mul_of_nonneg_right hC (show (0:ℝ) ≤ N by positivity)
  refine ⟨z,M,hz',hM,hx,(congrArg Andre.j hxy).trans hy,ha.trans hu,hc.trans hu,?_⟩
  rw [hv]
  have hB : ‖(dual M w)^12 * (disc w*F r) - (dual M τ)^12 * disc τ‖ ≤ T*(L*N)^12*δ :=
    error_term hp hq (hh.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity))) hd ht
  have hv' : δ^e*‖X r‖ ≤ S := calc
    _ = (δ^m)^n*‖X r‖ := by rw [←pow_mul]
    _ ≤ (H*‖r‖)^n*‖X r‖ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hδ n) (by positivity)
    _ ≤ _ := by rw [mul_pow,mul_assoc];exact mul_le_mul_of_nonneg_left hr (by positivity)
  have hT' : T ≤ T^12 := by simpa only [pow_one] using pow_le_pow_right₀ hT (by decide : 1 ≤ 12)
  have hS' : S ≤ S^(12*e) := by simpa only [pow_one] using pow_le_pow_right₀ hS (by omega : 1 ≤ 12*e)
  calc
    _ ≤ (T*(L*N)^12*δ)^e*‖X r‖ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hB e) (by positivity)
    _ = (T*(L*N)^12)^e*(δ^e*‖X r‖) := by rw [mul_pow,mul_assoc]
    _ ≤ (T^12*(L*N)^12)^e*S^(12*e) := mul_le_mul
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hT' (by positivity)) e)
      (hv'.trans hS') (by positivity) (by positivity)
    _ = _ := by rw [←mul_pow,←pow_mul,←mul_pow];congr 1;unfold C;ring

end
end ZilberPink.Legendre.CM.Node.HeckeTarget
