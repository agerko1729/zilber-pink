import ZilberPink.RationalCurves.Poles
import ZilberPink.PlaneCurves.Discriminant
import ZilberPink.HeckeRatio.AtInfinity

/-!
# An archimedean bound on a rational parameter disk

Compactness reduces the estimate to three local cases. The source
remains bounded, both invariants have a pole, or the source has a
pole and the target approaches an algebraic invariant.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart

open Filter Set Polynomial Pole
open scoped Topology
noncomputable section

variable {f : RationalChart} {s : ℂ}

def Arch (f : RationalChart) (k : ℕ) (s : ℂ) : Prop :=
  f.Good s → ∀ (N : ℕ), 0 < N → Correspondence N (f.X s+768) (f.Y s+768) → f.X s+768 ∉ Andre.singular →
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K], f.X s ∈ K → f.Y s ∈ K → f.weight s ∈ K →
      Real.log (max 1 ‖f.X s‖) ≤ k*(cost K N)^k

theorem Arch.mono {k l : ℕ} (h : Arch f k s) (hk : k ≤ l) : Arch f l s := by
  intro hs N hn hm ho K _ hx hy hw
  have hv := cost_one K hn
  exact (h hs N hn hm ho K hx hy hw).trans (mul_le_mul (Nat.cast_le.mpr hk)
    (pow_le_pow_right₀ hv hk) (pow_nonneg (zero_le_one.trans hv) _) (Nat.cast_nonneg _))

theorem arch_regular (hR : aeval s f.R ≠ 0) : ∃ k, ∀ᶠ r in 𝓝 (0:ℂ), Arch f k (s+r) := by
  have h : AnalyticAt ℂ (fun r => f.X (s+r)) 0 :=
    (analytic_value f.P s).div (analytic_value f.R s) (by rwa [add_zero])
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 ‖f.X (s+0)‖)
  refine ⟨k,?_⟩
  filter_upwards [h.continuousAt.norm.tendsto.eventually (gt_mem_nhds ((le_max_right ..).trans_lt hk))]
    with r hr
  intro _ N hn _ _ K _ _ _ _
  exact (Real.log_le_self (zero_le_one.trans (le_max_left ..))).trans
    ((max_le ((le_max_left ..).trans hk.le) hr.le).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (cost_one K hn))))

theorem arch_common (h : f.Valid) (hf : f.Free) (hr : aeval s f.R = 0) (ht : aeval s f.T = 0) :
    ∃ k, ∀ᶠ r in edge, Arch f k (s+r) := by
  obtain ⟨n,m,a,b,W,hx,hy,ha,hb,hc,hw,hw₀,he⟩ := common_units h hr ht
  obtain ⟨u⟩ := hx.lift
  obtain ⟨v⟩ := hy.lift
  have hh : ∀ᶠ r in edge, f.Good (s+r) ∧ 0 < (period n u.L r).im ∧ 0 < (period m v.L r).im ∧
      Delta.J (period n u.L r) = f.X (s+r) ∧ Delta.J (period m v.L r) = f.Y (s+r) := by
    filter_upwards [he,(high hx.1 u.hL).eventually (eventually_gt_atTop 0),
      (high hy.1 v.hL).eventually (eventually_gt_atTop 0),u.J_value,v.J_value] with r he hz hw hu hv
    exact ⟨he.1,hz,hw,hu,hv⟩
  obtain ⟨D,A,hD,_,hw'⟩ := rational_weights f.P f.R f.Q f.T h.2.1 h.2.2.2.2.1.le 1
  have hg : IsAlgebraic ℚ (a^m/b^n) := alg_div (ha.pow m) (hb.pow n)
  have hq : IsAlgebraic ℚ (W 0*a/b) := alg_div (hc.mul ha) hb
  obtain ⟨C,e,hC,h⟩ := hx.weighted_ordinary (B:=fun r => f.weight (s+r)) hy hw hw₀
    (he.mono fun _ h => h.2) hg hq u v (ratio_varies h hf hh _) hD A
  obtain ⟨L,hL,hg⟩ := hx.growth
  obtain ⟨k,hk⟩ := exists_nat_ge (L+n*C)
  refine ⟨max e k,?_⟩
  filter_upwards [h,hg,hx.large.eventually (eventually_ge_atTop 1)] with r h hg hl
  intro hs N hn hm ho K _ hx hy hw
  rw [max_eq_right hl]
  have hv := cost_one K hn
  have hW : Weights D A (f.X (s+r)) (f.Y (s+r)) (f.weight (s+r)) := by
    simpa only [X,Y,weight,IntermediateField.coe_one,one_mul] using hw' _ hs.1 hs.2
  have he : Real.log ‖r⁻¹‖ ≤ C*(cost K N)^e := h N hn hm ho K hx hy hw hW
  calc
    _ ≤ L+n*Real.log ‖r⁻¹‖ := hg
    _ ≤ (L+n*C)*(cost K N)^e := by
      rw [add_mul,mul_assoc]
      exact add_le_add (le_mul_of_one_le_right hL (one_le_pow₀ hv))
        (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
    _ ≤ _ := mul_le_mul (hk.trans (Nat.cast_le.mpr (le_max_right ..)))
      (pow_le_pow_right₀ hv (le_max_left ..)) (pow_nonneg (zero_le_one.trans hv) _) (Nat.cast_nonneg _)

/-!
# A pole of the first invariant with finite target

The second invariant approaches an algebraic value. After a fixed
rescaling, the first invariant times the denominator ratio tends
to one. The finite-period discriminant estimate applies to the
resulting algebraic multiplier.
-/

theorem mixed_units (h : f.Valid) (hr : aeval s f.R = 0) (ht : aeval s f.T ≠ 0) :
    ∃ (n : ℕ) (a : ℂ) (c : Coeff) (W : ℂ → ℂ),
      HasPole (fun r => f.X (s+r)+768) n a ∧ AnalyticAt ℂ (fun r => f.Y (s+r)+768) 0 ∧
      DiscMeasure (f.Y s+768) ∧ AnalyticAt ℂ W 0 ∧ W 0 = 1 ∧
      ∀ r : ℂ, f.Good (s+r) → W r = (c:ℂ)*f.weight (s+r)*(f.X (s+r)+768) := by
  have hs := alg_of_root h.2.2.1 hr
  have hp := value_ne h.1 hr
  let c : Coeff := ⟨aeval s f.T / aeval s f.P,mem_algebraicClosure_iff.mpr
    (alg_div (alg_value hs _) (alg_value hs _))⟩
  let W := fun r : ℂ => (c:ℂ) * (aeval (s+r) f.P + 768*aeval (s+r) f.R) / aeval (s+r) f.T
  have hW : AnalyticAt ℂ W 0 :=
    (analyticAt_const.mul ((analytic_value _ _).add (analyticAt_const.mul (analytic_value _ _)))).div
      (analytic_value _ _) (by rwa [add_zero])
  have hW₀ : W 0 = 1 := by
    unfold W
    rw [add_zero,hr,mul_zero,add_zero,show (c:ℂ) = aeval s f.T / aeval s f.P from rfl,
      div_mul_cancel₀ _ hp,div_self ht]
  have hY : IsAlgebraic ℚ (f.Y s+768) := (alg_div (alg_value hs f.Q) (alg_value hs f.T)).add
    (mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).natCast_mem 768))
  obtain ⟨n,a,_,⟨hn,ha,E,hE,hE₀,he⟩,_⟩ := pole_unit h.1 h.2.2.1 hr
  refine ⟨n,a,c,W,?_,((analytic_value _ _).div (analytic_value _ _) (by rwa [add_zero])).add
    analyticAt_const,algebraic_measure hY,hW,hW₀,?_⟩
  · refine ⟨hn,ha,fun r => E r+768*r^n,hE.add (analyticAt_const.mul (analyticAt_id.pow n)),
      by simp [hn.ne',hE₀],?_⟩
    exact he.mono fun r h => by simp only [h,add_mul,X]
  intro r hr
  obtain ⟨hr,ht⟩ := hr
  unfold W X weight
  field_simp

theorem mixed_parameter (h : f.Valid) (c : Coeff) (L : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] {s : ℂ},
      f.Good s → f.X s ∈ K → f.Y s ∈ K → f.weight s ∈ K →
      ∀ {A : MatZ} {N : ℕ} {z : ℂ}, 0 < N → A.det = N → 0 < z.im → f.X s+768 ∉ Andre.singular →
        Delta.J z = f.X s → Delta.J (frac A z) = f.Y s →
        ∃ k : ℕ, (k:ℝ) ≤ M*cost K N ∧
          RatioLog.Bounded ((N:ℂ)^12*slash A z*((c:ℂ)*f.weight s)) k k ∧ L*N ≤ (2:ℝ)^k := by
  let F := IntermediateField.adjoin ℚ {(c:ℂ)}
  have : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional
    (mem_algebraicClosure_iff.mp c.property).isIntegral
  obtain ⟨C,hC,hb⟩ := f.parameter_values h c L F
  refine ⟨C,hC,?_⟩
  intro K _ s hs hx hy hw A N z hN hA hz ho hj hj'
  let E := F ⊔ K
  have hc : (c:ℂ) ∈ E := (show F ≤ E from le_sup_left) (IntermediateField.mem_adjoin_simple_self ℚ _)
  have hK : K ≤ E := le_sup_right
  obtain ⟨k,hk,hb,hl⟩ := hb K s (hK hx) (hK hy) (E.mul_mem hc (hK hw)) hs hN hA hz ho hj.symm hj'.symm
  exact ⟨k,by rwa [mul_assoc] at hk,hb,hl⟩

theorem mixed_estimate (h : f.Valid) (hr : aeval s f.R = 0) (ht : aeval s f.T ≠ 0) :
    ∃ (C : ℝ) (e : ℕ), ∀ᶠ r in edge, f.Good (s+r) →
      ∀ (N : ℕ), 0 < N → Correspondence N (f.X (s+r)+768) (f.Y (s+r)+768) → f.X (s+r)+768 ∉ Andre.singular →
        ∀ (K : IntermediateField ℚ ℂ) [NumberField K], f.X (s+r) ∈ K → f.Y (s+r) ∈ K → f.weight (s+r) ∈ K →
          Real.log (max 1 ‖f.X (s+r)‖) ≤ C*(cost K N)^e := by
  obtain ⟨n,a,c,W,hx,hy,⟨τ,hτ,hj,A,p,hs⟩,hW,hW₀,hw⟩ := mixed_units h hr ht
  obtain ⟨L,e,hL,_,hl⟩ := limit_approx hx hy (by rw [add_zero,hj]) hτ hW hW₀
  obtain ⟨D,hD,hd⟩ := mixed_parameter h c L
  let U := (e:ℝ)*((A:ℝ)*D^p+12*D)
  refine ⟨U+1,p+1,?_⟩
  filter_upwards [hl,hx.large.eventually (eventually_ge_atTop 768)] with r hl hu
  intro hgood N hN hc ho K _ hx hy hb
  obtain ⟨z,M,hz,hM,hx',hy',ha,hc,he⟩ := hl hN hc
  obtain ⟨k,hk,hb,hn⟩ := hd K hgood hx hy hb hN hM hz ho (add_right_cancel hx') (add_right_cancel hy')
  have hh : f.X (s+r)+768 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hu)
  rw [hw r hgood,mul_div_cancel_right₀ _ hh] at he
  have hcol : M 0 0 ≠ 0 ∨ M 1 0 ≠ 0 := by
    by_contra! hh
    rw [Matrix.det_fin_two,hh.1,hh.2,zero_mul,mul_zero,sub_zero] at hM
    omega
  have hg := hs k _ hb (M 0 0) (M 1 0) (by exact_mod_cast ha.trans hn) (by exact_mod_cast hc.trans hn) hcol
  have hv := cost_one K hN
  have hb : Real.log ‖f.X (s+r)+768‖ ≤ U*(cost K N)^(p+1) :=
    log_estimate A p e k (norm_pos_iff.mpr hh) hD hv hk hg.le
      (he.trans (pow_le_pow_left₀ (by positivity) hn _))
  have he : max 1 ‖f.X (s+r)‖ ≤ 2*‖f.X (s+r)+768‖ := by
    have ht := norm_sub_le (f.X (s+r)+768) (768:ℂ)
    rw [add_sub_cancel_right] at ht
    norm_num at ht
    exact max_le (by linarith) (by linarith)
  have hg := Real.log_le_log (zero_lt_one.trans_le (le_max_left ..)) he
  rw [Real.log_mul two_ne_zero (norm_ne_zero_iff.mpr hh)] at hg
  have hi : 1 ≤ (cost K N)^(p+1) := one_le_pow₀ hv
  linarith only [hb,hg,hi,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem arch_mixed (h : f.Valid) (hr : aeval s f.R = 0) (ht : aeval s f.T ≠ 0) :
    ∃ k, ∀ᶠ r in edge, Arch f k (s+r) := by
  obtain ⟨C,e,h⟩ := mixed_estimate h hr ht
  obtain ⟨k,hk⟩ := exists_nat_ge C
  refine ⟨max e k,?_⟩
  filter_upwards [h] with r h
  intro hs N hn hm ho K _ hx hy hb
  have hv := cost_one K hn
  exact (h hs N hn hm ho K hx hy hb).trans (mul_le_mul (hk.trans (Nat.cast_le.mpr (le_max_right ..)))
    (pow_le_pow_right₀ hv (le_max_left ..)) (pow_nonneg (zero_le_one.trans hv) _) (Nat.cast_nonneg _))

theorem arch_local (h : f.Valid) (hf : f.Free) (s : ℂ) : ∃ k, ∀ᶠ t in 𝓝 s, Arch f k t := by
  have he : ∃ k, ∀ᶠ r in 𝓝 (0:ℂ), Arch f k (s+r) := by
    by_cases hr : aeval s f.R = 0
    · have ha : ∃ k, ∀ᶠ r in edge, Arch f k (s+r) := by
        by_cases ht : aeval s f.T = 0
        · exact arch_common h hf hr ht
        exact arch_mixed h hr ht
      obtain ⟨k,hk⟩ := ha
      refine ⟨k,?_⟩
      filter_upwards [eventually_nhdsWithin_iff.mp hk] with r hk
      by_cases h : r = 0
      · rw [h,add_zero]
        exact fun hs => (hs.1 hr).elim
      exact hk h
    exact arch_regular hr
  obtain ⟨k,hk⟩ := he
  have ht : Tendsto (fun t : ℂ => t-s) (𝓝 s) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_id.sub_const s : Tendsto (fun t : ℂ => t-s) (𝓝 s) (𝓝 (s-s)))
  exact ⟨k,(ht.eventually hk).mono fun t h => by rwa [add_sub_cancel] at h⟩

theorem arch_disk (h : f.Valid) (hf : f.Free) :
    ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ∀ s : ℂ, ‖s‖ ≤ 1 → f.Good s →
      ∀ (N : ℕ), 0 < N → Correspondence N (f.X s+768) (f.Y s+768) → f.X s+768 ∉ Andre.singular →
        ∀ (K : IntermediateField ℚ ℂ) [NumberField K], f.X s ∈ K → f.Y s ∈ K → f.weight s ∈ K →
          Real.log (max 1 ‖f.X s‖) ≤ C*((Module.finrank ℚ K:ℝ)*(1+Real.log N))^e := by
  classical
  choose k hk using arch_local h hf
  let W := fun s : ℂ => {t : ℂ | Arch f (k s) t}
  obtain ⟨T,_,hT⟩ := (isCompact_closedBall (0:ℂ) 1).elim_nhds_subcover W (fun s _ => hk s)
  let e := max 1 (T.sup k)
  refine ⟨e,e,Nat.one_le_cast.mpr (le_max_left ..),fun s hs => ?_⟩
  obtain ⟨t,ht,hw⟩ := mem_iUnion₂.mp (hT (by simpa only [Metric.mem_closedBall,dist_zero_right] using hs))
  exact Arch.mono hw ((Finset.le_sup ht).trans (le_max_right ..))

end
end ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart

/-! # Conjugation of a parametrized pair -/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart
open Set Polynomial
noncomputable section

variable {f : RationalChart}

def conjugate (f : RationalChart) (σ : ℂ ≃+* ℂ) : RationalChart :=
  ⟨f.P.map (restrictAut σ),f.R.map (restrictAut σ),f.Q.map (restrictAut σ),f.T.map (restrictAut σ)⟩

theorem Valid.conjugate (h : f.Valid) (σ : ℂ ≃+* ℂ) : (f.conjugate σ).Valid := by
  let g := mapRingHom (restrictAut σ)
  refine ⟨h.1.map g,h.2.1.map g,?_⟩
  simpa [RationalChart.conjugate] using h.2.2

theorem conjugate_values (f : RationalChart) (σ : ℂ ≃+* ℂ) (s : ℂ) :
    ((f.conjugate σ).Good (σ s) ↔ f.Good s) ∧ (f.conjugate σ).X (σ s) = σ (f.X s) ∧
    (f.conjugate σ).Y (σ s) = σ (f.Y s) ∧ (f.conjugate σ).weight (σ s) = σ (f.weight s) := by
  have he (p : Polynomial Coeff) : aeval (σ s) (p.map (restrictAut σ)) = σ (aeval s p) := by
    change eval₂ _ _ _ = σ.toRingHom (eval₂ _ _ _)
    rw [eval₂_map,hom_eval₂]
    rfl
  simp [Good,X,Y,weight,conjugate,he]

private theorem shift (σ : ℂ ≃+* ℂ) (z : ℂ) : σ (z+768) = σ z+768 := by
  rw [map_add,map_ofNat]

theorem Free.conjugate (h : f.Free) (σ : ℂ ≃+* ℂ) : (f.conjugate σ).Free := by
  intro N hn
  obtain ⟨s,hs,he⟩ := h N hn
  obtain ⟨ht,hu,hv,_⟩ := f.conjugate_values σ s
  refine ⟨σ s,ht.mpr hs,fun hh => he ?_⟩
  rw [hu,hv,←shift,←shift] at hh
  simpa only [RingEquiv.symm_apply_apply] using hh.map hn σ.symm

private theorem finite_polynomials (p : Polynomial Coeff) :
    (range fun σ : ℂ ≃+* ℂ => p.map (restrictAut σ)).Finite := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    apply ((hp.prod hq).image (fun x => x.1+x.2)).subset
    rintro _ ⟨σ,rfl⟩
    exact ⟨(_, _),⟨mem_range_self σ,mem_range_self σ⟩,(Polynomial.map_add ..).symm⟩
  | monomial n x =>
    have hx : IsAlgebraic ℚ (x:ℂ) := mem_algebraicClosure_iff.mp x.property
    have h := (finite_conjugates hx).preimage (f:=fun y : Coeff => (y:ℂ)) Subtype.val_injective.injOn
    apply (h.image (fun y => monomial n y)).subset
    rintro _ ⟨σ,rfl⟩
    exact ⟨restrictAut σ x,mem_range_self σ,(Polynomial.map_monomial ..).symm⟩

theorem finite_charts (f : RationalChart) : (range f.conjugate).Finite := by
  have h := ((finite_polynomials f.P).prod (finite_polynomials f.R)).prod
    ((finite_polynomials f.Q).prod (finite_polynomials f.T))
  apply (h.image (fun x => RationalChart.mk x.1.1 x.1.2 x.2.1 x.2.2)).subset
  rintro _ ⟨σ,rfl⟩
  exact ⟨((_,_),(_,_)),⟨⟨mem_range_self σ,mem_range_self σ⟩,mem_range_self σ,mem_range_self σ⟩,rfl⟩

end
end ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart

/-! # Bounds on every conjugate of a matched pair -/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart
open Set
noncomputable section
variable {f : RationalChart}

def ArchBound (f : RationalChart) (S : Set ℂ) (C : ℝ) (e : ℕ) : Prop :=
  ∀ s ∈ S, f.Good s → ∀ (N : ℕ), 0 < N → Correspondence N (f.X s+768) (f.Y s+768) →
    f.X s+768 ∉ Andre.singular → ∀ (K : IntermediateField ℚ ℂ) [NumberField K],
      f.X s ∈ K → f.Y s ∈ K → f.weight s ∈ K → Real.log (max 1 ‖f.X s‖) ≤ C*(Pole.cost K N)^e

theorem ArchBound.enlarge {S : Set ℂ} {C D : ℝ} {e n : ℕ} (h : f.ArchBound S C e)
    (hD : 0 ≤ D) (hc : C ≤ D) (he : e ≤ n) : f.ArchBound S D n := by
  intro s hs hg N hn hr ho K _ hx hy hw
  have hm := Pole.cost_one K hn
  exact (h s hs hg N hn hr ho K hx hy hw).trans
    (mul_le_mul hc (pow_le_pow_right₀ hm he) (by positivity) hD)

theorem arch_all (h : f.Valid) (hf : f.Free) :
    ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ f.ArchBound univ C e := by
  obtain ⟨A,k,_,ha⟩ := arch_disk h hf
  obtain ⟨B,l,_,hb⟩ := arch_disk h.reverse (hf.reverse h)
  change f.ArchBound {s | ‖s‖≤1} A k at ha
  change f.reverse.ArchBound {s | ‖s‖≤1} B l at hb
  let C := max 1 (max A B)
  have hc : 1 ≤ C := le_max_left ..
  refine ⟨C,max k l,hc,fun s _ hg N hn hr ho K _ hx hy hw => ?_⟩
  by_cases hs : ‖s‖ ≤ 1
  · exact ha.enlarge (zero_le_one.trans hc) ((le_max_left A B).trans (le_max_right ..))
      (le_max_left ..) s hs hg N hn hr ho K hx hy hw
  have hs' : s ≠ 0 := by rintro rfl;simp at hs
  have hi : ‖s⁻¹‖ ≤ 1 := by rw [norm_inv];exact inv_le_one_of_one_le₀ (le_of_not_ge hs)
  obtain ⟨hh,he,hv,ht⟩ := reverse_values h hs'
  have hy' := hb.enlarge (zero_le_one.trans hc) ((le_max_right A B).trans (le_max_right ..))
    (le_max_right k l) s⁻¹ hi (hh.mpr hg) N hn
  rw [he,hv,ht] at hy'
  exact hy' hr ho K hx hy hw

theorem arch_orbit (h : f.Valid) (hf : f.Free) :
    ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧
      ∀ {s : ℂ}, f.Good s → ∀ {N : ℕ}, 0 < N → Correspondence N (f.X s+768) (f.Y s+768) →
        f.X s+768 ∉ Andre.singular → ∀ (K : IntermediateField ℚ ℂ) [NumberField K],
          f.X s ∈ K → f.Y s ∈ K → f.weight s ∈ K → ∀ σ : ℂ ≃+* ℂ,
          max ‖σ (f.X s)‖ 1 ≤ Real.exp (C*(Pole.cost K N)^e) := by
  have : Finite (range f.conjugate) := f.finite_charts.to_subtype
  have hg (g : range f.conjugate) :
      ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ g.val.ArchBound univ C e := by
    obtain ⟨σ,he⟩ := g.property
    rw [←he]
    exact arch_all (h.conjugate _) (hf.conjugate _)
  choose a b ha hb using hg
  obtain ⟨C,hC⟩ := Finite.exists_le a
  obtain ⟨e,he⟩ := Finite.exists_le b
  have hc : 1 ≤ C := (ha ⟨_,mem_range_self (RingEquiv.refl ℂ)⟩).trans (hC _)
  refine ⟨C,e,hc,fun {s} hs {N} hn hr ho K _ hx hy hw σ => ?_⟩
  let G : range f.conjugate := ⟨_,mem_range_self σ⟩
  let φ := σ.toRingHom.toRatAlgHom
  let L := K.map φ
  let g := K.equivMap φ
  have : FiniteDimensional ℚ L := g.toLinearEquiv.finiteDimensional
  have : NumberField L := NumberField.of_module_finite ℚ L
  have hdeg : Module.finrank ℚ K = Module.finrank ℚ L := g.toLinearEquiv.finrank_eq
  have hm {x : ℂ} (hh : x ∈ K) : σ x ∈ L := (g ⟨x,hh⟩).property
  obtain ⟨ht,h₁,h₂,h₃⟩ := f.conjugate_values σ s
  have hh : (f.conjugate σ).ArchBound univ C e :=
    (hb G).enlarge (zero_le_one.trans hc) (hC G) (he G)
  have hv := hh (σ s) (mem_univ _) (ht.mpr hs) N hn
  rw [h₁,h₂,h₃,←shift,←shift] at hv
  have hv' := hv (hr.map hn σ) (ordinary_conjugate ho σ) L (hm hx) (hm hy) (hm hw)
  rw [max_comm,Pole.cost,←hdeg] at hv'
  exact (Real.log_le_iff_le_exp (by positivity)).mp hv'

end
end ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart
