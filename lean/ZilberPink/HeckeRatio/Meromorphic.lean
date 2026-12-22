import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import ZilberPink.HeckeRatio.Distance
import ZilberPink.HeckeRatio.Sheets
import Mathlib.Algebra.Polynomial.Bivariate

namespace ZilberPink.Legendre.CM.Node.Pole

open Filter Set
open scoped Topology
noncomputable section

/-- No countable exceptional set contains all values near a pole. -/
theorem HasPole.escapes {X : ℂ → ℂ} {n : ℕ} {a : ℂ} (h : HasPole X n a)
    {S : Set ℂ} (hc : S.Countable) : ∃ᶠ r in edge, X r ∉ S := by
  obtain ⟨hn,ha,E,hE,h₀,he⟩ := h
  let f := fun r : ℂ => r^n/E r
  have hf : AnalyticAt ℂ f 0 := (analyticAt_id.pow n).div hE (h₀.symm ▸ ha)
  have hz : f 0 = 0 := by simp [f,hn.ne']
  rcases hf.eventually_constant_or_nhds_le_map_nhds with h|h
  · obtain ⟨r,hr,hh,h'⟩ := (eventually_mem_nhdsWithin.and ((h.filter_mono
      (show edge ≤ 𝓝 0 from nhdsWithin_le_nhds)).and
      ((hE.continuousAt.eventually_ne (h₀.symm ▸ ha)).filter_mono nhdsWithin_le_nhds))).exists
    exact (div_ne_zero (pow_ne_zero n (show r ≠ 0 from hr)) h' (hh.trans hz)).elim
  let T := insert 0 ((fun s : ℂ => s⁻¹) '' S)
  have ht : T.Countable := (hc.image _).insert _
  by_contra! h'
  have hp : ∀ᶠ r in edge, f r ∈ T := by
    filter_upwards [he,h',self_mem_nhdsWithin] with r he hr h₁
    refine mem_insert_of_mem _ ⟨X r,hr,?_⟩
    dsimp only [f]
    rw [he,div_eq_mul_inv,mul_inv_rev,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero n (show r ≠ 0 from h₁)),one_mul]
  have hp' : ∀ᶠ r in 𝓝 0, f r ∈ T := by
    filter_upwards [eventually_nhdsWithin_iff.mp hp] with r hr
    by_cases hn : r = 0
    · rw [hn,hz];exact mem_insert _ _
    exact hr hn
  have hm : T ∈ 𝓝 (f 0) := h hp'
  obtain ⟨r,hr,hn⟩ := mem_closure_iff_nhds.mp (ht.dense_compl ℂ (f 0)) T hm
  exact hn hr

end
end ZilberPink.Legendre.CM.Node.Pole

namespace ZilberPink.Legendre.CM.Node.Pole

open Filter Set
open scoped Topology
noncomputable section

variable {X : ℂ → ℂ} {n : ℕ} {a : ℂ}

/-- Agreement with the meromorphic order and first Laurent coefficient. -/
theorem hasPole_iff (hn : 0 < n) :
    HasPole X n a ↔ MeromorphicAt X 0 ∧ meromorphicOrderAt X 0 = (-(n:ℤ):ℤ) ∧
      meromorphicTrailingCoeffAt X 0 = a := by
  constructor
  · rintro ⟨_,ha,E,hE,h₀,he⟩
    have he' : X =ᶠ[edge] fun r => (r-0)^(-(n:ℤ)) • E r := by
      filter_upwards [he,self_mem_nhdsWithin] with r he hr
      rw [sub_zero,smul_eq_mul,zpow_neg,zpow_natCast,he]
      exact (inv_mul_cancel_left₀ (pow_ne_zero n (show r ≠ 0 from hr)) (X r)).symm.trans
        (by rw [mul_comm (X r)])
    have h : MeromorphicAt X 0 := by
      rw [MeromorphicAt.meromorphicAt_congr he']
      fun_prop
    exact ⟨h,(meromorphicOrderAt_eq_int_iff h).mpr ⟨E,hE,h₀.symm ▸ ha,he'⟩,
      (hE.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE (h₀.symm ▸ ha) he').trans h₀⟩
  rintro ⟨h,ho,hc⟩
  obtain ⟨E,hE,ha,he⟩ := (meromorphicOrderAt_eq_int_iff h).mp ho
  have h₀ := (hE.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE ha he).symm.trans hc
  refine ⟨hn,h₀ ▸ ha,E,hE,h₀,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with r he hr
  rw [he,sub_zero,smul_eq_mul,zpow_neg,zpow_natCast,mul_right_comm,
    inv_mul_cancel₀ (pow_ne_zero n (show r ≠ 0 from hr)),one_mul]

theorem HasPole.shift (h : HasPole X n a) (c : ℂ) : HasPole (fun r => X r+c) n a := by
  obtain ⟨hn,ha,E,hE,h₀,he⟩ := h
  refine ⟨hn,ha,fun r => E r+c*r^n,hE.add (analyticAt_const.mul (analyticAt_id.pow n)),?_,?_⟩
  · simp [h₀,hn.ne']
  filter_upwards [he] with r he
  simp only [he,add_mul]

theorem HasPole.growth (h : HasPole X n a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r in edge, Real.log ‖X r‖ ≤ C + (n:ℝ)*Real.log ‖r⁻¹‖ := by
  obtain ⟨_,ha,E,hE,h₀,he⟩ := h
  let C := ‖a‖+1
  have h₁ : ∀ᶠ r in 𝓝 0, ‖E r‖ < C :=
    hE.continuousAt.norm.tendsto.eventually (gt_mem_nhds (by rw [h₀];exact lt_add_one _))
  refine ⟨C,by positivity,?_⟩
  filter_upwards [he,h₁.filter_mono nhdsWithin_le_nhds,
    (hE.continuousAt.eventually_ne (h₀.symm ▸ ha)).filter_mono nhdsWithin_le_nhds]
    with r he hh hr
  have hg := (Real.log_le_self (norm_nonneg (E r))).trans hh.le
  rw [he] at hr hg
  rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (left_ne_zero_of_mul hr))
    (norm_ne_zero_iff.mpr (right_ne_zero_of_mul hr)),norm_pow,Real.log_pow] at hg
  rw [norm_inv,Real.log_inv]
  linarith only [hg]

end
end ZilberPink.Legendre.CM.Node.Pole

/-!
# Algebraicity of a leading ratio at a common pole

The leading coefficients themselves depend on the local parameter.
Their ratio is algebraic if a complex plane equation holds at
algebraic pairs arbitrarily close to the puncture.
-/

namespace ZilberPink.Legendre.CM.Node.Pole

open Filter Set AtInfinity CuspFace
open scoped Topology
noncomputable section

variable {X Y : ℂ → ℂ} {n : ℕ} {a b : ℂ}

theorem HasPole.large (h : HasPole X n a) : Tendsto (fun r => ‖X r‖) edge atTop := by
  apply tendsto_norm_atTop_iff_cobounded.mpr
  apply tendsto_cobounded_of_meromorphicOrderAt_neg
  rw [((hasPole_iff h.1).mp h).2.1]
  exact_mod_cast neg_neg_of_pos (Int.natCast_pos.mpr h.1)

theorem HasPole.relative (hx : HasPole X n a) (hy : HasPole Y n b) :
    Tendsto (fun r => X r/Y r) edge (𝓝 (a/b)) := by
  obtain ⟨_,_,E,hE,e,h⟩ := hx
  obtain ⟨_,hb,F,hF,f,k⟩ := hy
  have hv : Tendsto (fun r => E r/F r) edge (𝓝 (a/b)) := by
    rw [←e,←f]
    exact (hE.div hF (f.symm ▸ hb)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hv.congr' ?_
  filter_upwards [h,k,self_mem_nhdsWithin] with r hr hs hn
  rw [hr,hs,mul_div_mul_right _ _ (pow_ne_zero n (show r ≠ 0 from hn))]

private theorem annulus (hx : HasPole X n a) (hy : HasPole Y n b) :
    ∃ C : ℝ, ∀ᶠ r in edge, Annulus C (X r) (Y r/X r) := by
  have hp : 0 < ‖b/a‖ := norm_pos_iff.mpr (div_ne_zero hy.2.1 hx.2.1)
  let C := |Real.log ‖b/a‖|+1
  have hC : |Real.log ‖b/a‖| < C := lt_add_one _
  have hlo : Real.exp (-C) < ‖b/a‖ := by rw [←Real.exp_log hp];exact Real.exp_lt_exp.mpr (abs_lt.mp hC).1
  have hhi : ‖b/a‖ < Real.exp C := by rw [←Real.exp_log hp];exact Real.exp_lt_exp.mpr (abs_lt.mp hC).2
  have ht := (hy.relative hx).norm
  exact ⟨C,((hx.large.eventually (eventually_ge_atTop 1)).and
    ((ht.eventually (lt_mem_nhds hlo)).and (ht.eventually (gt_mem_nhds hhi)))).mono
      fun _ h => ⟨h.1,h.2.1.le,h.2.2.le⟩⟩

theorem HasPole.face_zero (hx : HasPole X n a) (hy : HasPole Y n b) {P : Bivar}
    (he : ∃ᶠ r in edge, value P (X r) (Y r) = 0) :
    (face P (1,1)).eval (b/a) = 0 := by
  by_contra hn
  obtain ⟨C,h⟩ := annulus hx hy
  obtain ⟨K,_,hK⟩ := CuspFace.upper P (1,1) C
  have hv : Tendsto (fun r => ‖(face P (1,1)).eval (Y r/X r)‖) edge
      (𝓝 ‖(face P (1,1)).eval (b/a)‖) :=
    ((face P (1,1)).continuous.continuousAt.tendsto.comp (hy.relative hx)).norm
  have ht := Tendsto.atTop_mul_pos (norm_pos_iff.mpr hn) hx.large hv
  obtain ⟨r,hr,h,h'⟩ := (he.and_eventually (h.and (ht.eventually (eventually_gt_atTop K)))).exists
  exact h'.not_ge (hK _ _ h (by
    simpa only [pow_one,div_mul_cancel₀ _ (norm_pos_iff.mp (zero_lt_one.trans_le h.large))] using hr))

theorem HasPole.algebraic_ratio (hx : HasPole X n a) (hy : HasPole Y n b) {P : Bivar}
    (hP : P ≠ 0) (he : ∃ᶠ r in edge,
      IsAlgebraic ℚ (X r) ∧ IsAlgebraic ℚ (Y r) ∧ value P (X r) (Y r) = 0) :
    IsAlgebraic ℚ (a/b) := by
  obtain ⟨Q,hQ,ha,h⟩ := exists_algebraic hP
  have hf := hx.face_zero hy (he.mono fun r hr => h _ _ hr.1 hr.2.1 hr.2.2)
  have hv := ha.face_root (1,1) ((Polynomial.mem_roots (face_ne hQ (by decide))).mpr hf)
  rw [←inv_div]
  exact hv.inv

/-- Only the eligible parameter values need to satisfy the equation.
No arithmetic assumption on the local parameter is needed. -/
theorem HasPole.archimedean (hx : HasPole X n a) (hy : HasPole Y n b) {P : Bivar} (hP : P ≠ 0)
    (p : Chart X Y (a/b)) (ha : ¬∀ᶠ r in edge, disc (p.w r) / disc (p.z r) = a/b)
    (M : ℝ) {B : ℕ} (hb : 0 < B) :
    ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ∀ᶠ r in edge,
      IsAlgebraic ℚ (X r) → IsAlgebraic ℚ (Y r) → value P (X r) (Y r) = 0 →
      ∀ (N : ℕ) (A : MatZ) (z : ℂ), 0 < N → A.det = N → 0 < z.im →
        Delta.J z = X r → Delta.J (frac A z) = Y r →
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (u : K),
        (u:ℂ) = (N:ℂ)^12*slash A z → IsIntegral ℤ ((B:K)*u) →
        (∀ σ : K →+* ℂ, ‖σ u‖ ≤ M*(N:ℝ)^12) →
        Real.log ‖r⁻¹‖ ≤ C*((Module.finrank ℚ K : ℝ)*(1+Real.log N))^e := by
  by_cases h : ∃ᶠ r in edge, IsAlgebraic ℚ (X r) ∧ IsAlgebraic ℚ (Y r) ∧ value P (X r) (Y r) = 0
  · obtain ⟨C,e,hC,h⟩ := p.archimedean (hx.algebraic_ratio hy hP h) ha M hb
    exact ⟨C,e,hC,h.mono fun _ h _ _ _ => h⟩
  refine ⟨1,0,le_rfl,?_⟩
  exact (not_frequently.mp h).mono fun _ h hi hj he => (h ⟨hi,hj,he⟩).elim

end
end ZilberPink.Legendre.CM.Node.Pole

/-!
# Common poles on algebraic curves of pairs

Off the diagonal the constant-ratio locus projects to a countable
set, whereas the source invariant has a pole. Algebraicity of the
limiting ratio follows from any equation of the curve as soon as
algebraic pairs occur arbitrarily near the puncture.
-/

namespace ZilberPink.Legendre.CM.Node.Pole

open Filter Set Coordinates ModelObj TriangleCusp AtInfinity
open scoped Topology
noncomputable section

variable {X Y : ℂ → ℂ} {n : ℕ} {a b : ℂ} {Z : Subvariety (target 2).X}

theorem HasPole.distinct (hx : HasPole X n a) (hy : HasPole Y n b)
    (hn : ¬∀ᶠ r in edge, X r = Y r) : ∀ᶠ r in edge, X r ≠ Y r := by
  obtain ⟨_,_,E,hE,_,he⟩ := hx
  obtain ⟨_,_,F,hF,_,hf⟩ := hy
  rcases hE.eventually_eq_or_eventually_ne hF with h|h
  · exfalso
    apply hn
    filter_upwards [he,hf,h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r he hf hh hr
    exact mul_right_cancel₀ (pow_ne_zero n (show r ≠ 0 from hr)) (he.symm.trans (hh.trans hf))
  exact (h.and (he.and hf)).mono fun _ hh he => hh.1 (by rw [hh.2.1,hh.2.2,he])

theorem HasPole.varies (hx : HasPole X n a) (hy : HasPole Y n b)
    (hd : sdim Z ≤ 1) (hm : ∀ᶠ r in edge, into ![X r+768,Y r+768] ∈ (Z : Set _))
    (hn : ¬∀ᶠ r in edge, X r = Y r) {R : ℂ} (p : Chart X Y R) (c : ℂ) :
    ¬∀ᶠ r in edge, disc (p.w r) / disc (p.z r) = c := by
  intro h
  apply (hx.shift 768).escapes (Continuation.countable_curve Z hd c⁻¹)
  filter_upwards [hm,hx.distinct hy hn,h,p.J_value,p.high_z.eventually (eventually_gt_atTop 0),
    p.high_w.eventually (eventually_gt_atTop 0)] with r hm hn h hj hz hw
  intro he
  apply he
  refine ⟨Y r+768,hm,fun h => hn (add_right_cancel h),p.z r,p.w r,hz,hw,
    congrArg (·+768) hj.1,congrArg (·+768) hj.2,?_⟩
  rw [←h,inv_div,div_mul_cancel₀ _ (disc_ne hw)]

private theorem separator (hd : sdim Z ≤ 1) :
    ∃ P : Bivar, P ≠ 0 ∧ ∀ x y, into ![x,y] ∈ (Z : Set _) → AtInfinity.value P y x = 0 := by
  open Polynomial Polynomial.Bivariate in
  have hn : (Z : Set (target 2).X) ≠ univ := by
    intro h
    have he : Z = whole (target 2).X := SetLike.coe_injective h
    rw [he,show sdim (whole (target 2).X) = 2 from AffinePrincipal.dimension _ _] at hd
    omega
  obtain ⟨P,hP,h⟩ := AffinePrincipal.exists_separator _ _ Z.isClosed hn
  let φ := (equivMvPolynomial ℂ).symm
  refine ⟨φ P,by simpa only [map_zero] using φ.injective.ne hP,fun x y hxy => ?_⟩
  have he : (aevalAeval x y).comp φ.toAlgHom = MvPolynomial.aeval ![x,y] := by
    ext i
    fin_cases i <;> simp [φ]
  have hh : MvPolynomial.eval ![x,y] P = 0 := by
    simpa only [into,AffinePrincipal.back_into] using h _ hxy
  rw [AtInfinity.value,eval₂_evalRingHom,←coe_aevalAeval_eq_evalEval]
  exact (DFunLike.congr_fun he P).trans hh

/-- Uniform in the index, number field and marked pair. The bounds
on the integral multiple and its conjugates are arithmetic inputs. -/
theorem HasPole.ordinary (hx : HasPole X n a) (hy : HasPole Y n b)
    (hd : sdim Z ≤ 1) (hm : ∀ᶠ r in edge, into ![X r+768,Y r+768] ∈ (Z : Set _))
    (hn : ¬∀ᶠ r in edge, X r = Y r) (M : ℝ) {B : ℕ} (hb : 0 < B) :
    ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ∀ᶠ r in edge,
      ∀ (N : ℕ), 0 < N → Correspondence N (X r+768) (Y r+768) → X r+768 ∉ Andre.singular →
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K], X r ∈ K → Y r ∈ K →
        (∀ (A : MatZ) (z : ℂ), A.det = N → 0 < z.im →
          X r = Delta.J z → Y r = Delta.J (frac A z) →
          let u := (N:ℂ)^12*slash A z
          IsIntegral ℤ ((B:ℂ)*u) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ u‖ ≤ M*(N:ℝ)^12) →
        Real.log ‖r⁻¹‖ ≤ C*((Module.finrank ℚ K : ℝ)*(1+Real.log N))^e := by
  by_cases h : ∃ᶠ r in edge, IsAlgebraic ℚ (X r+768) ∧ IsAlgebraic ℚ (Y r+768)
  · obtain ⟨P,hP,he⟩ := separator hd
    have hr := (hy.shift 768).algebraic_ratio (hx.shift 768) hP
      ((h.and_eventually hm).mono fun _ h => ⟨h.1.2,h.1.1,he _ _ h.2⟩)
    obtain ⟨p⟩ := hx.chart hy
    exact p.ordinary (by rw [←inv_div];exact hr.inv) (hx.varies hy hd hm hn p _) M hb
  refine ⟨1,0,le_rfl,?_⟩
  filter_upwards [not_frequently.mp h] with r h
  intro N _ _ _ K _ hk hl _
  have ha (x : ℂ) (h : x ∈ K) : IsAlgebraic ℚ (x+768) := by
    have e := (IsIntegral.of_finite ℚ ((⟨x,h⟩ : K)+768)).map K.val
    exact e.isAlgebraic
  exact (h ⟨ha _ hk,ha _ hl⟩).elim

end
end ZilberPink.Legendre.CM.Node.Pole
