import ZilberPink.PlaneCurves.Discriminant
import ZilberPink.Reciprocal.Equations

/-!
# The archimedean estimate at a cusp and a finite target
-/

/-!
## An ordinary Hecke match at a pole with finite target

The two original modular invariants are `X r + 768` and `T r`.
The supplied algebraic weight compensates for the pole up to a
fixed algebraic factor and an analytic unit. The estimate does
not require the local parameter to be algebraic.
-/

namespace ZilberPink.RatioLog
noncomputable section

theorem Bounded.mul {x y : ℂ} {d e m n : ℕ} (hx : Bounded x d m) (hy : Bounded y e n) :
    Bounded (x*y) (d*e) (m+n) := by
  obtain ⟨K, hK, u, v, hu, hv, hd, ⟨C⟩⟩ := hx.join hy
  letI := hK
  refine ⟨K, hK, u*v, congrArg₂ (· * ·) hu hv, hd, C.a*C.b, Nat.mul_pos C.apos C.bpos, ?_, ?_⟩
  · rw [pow_add]
    exact Nat.mul_le_mul C.a_le C.b_le
  rw [Nat.cast_mul, mul_mul_mul_comm]
  exact C.first.mul C.second

end
end ZilberPink.RatioLog

namespace ZilberPink.Legendre.CM.Node.HeckeTarget
open Filter Pole
noncomputable section

theorem mixed_limit {X T W : ℂ → ℂ} {n : ℕ} {a c : ℂ}
    (hx : HasPole X n a) (ht : AnalyticAt ℂ T 0) (hs : DiscMeasure (T 0))
    (hw : AnalyticAt ℂ W 0) (hw₀ : W 0 = 1) (hc : IsAlgebraic ℚ c) {D : ℕ} (hD : 0 < D) (A : ℝ) :
    ∃ k : ℕ, ∀ᶠ r in edge, ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (y β : ℂ) (N : ℕ),
      X r ∈ K → y ∈ K → β ∈ K → T r = y+768 → W r = c*β*(X r+768) →
      Weights D A (X r) y β → 0 < N → Correspondence N (X r+768) (y+768) →
      X r+768 ∉ Andre.singular → Real.log (max ‖X r‖ 1) ≤ k*(cost K N)^k := by
  obtain ⟨τ, hτ, hj, B, p, hs⟩ := hs
  obtain ⟨L, e, hL, _, hl⟩ := limit_approx (hx.shift 768) ht hj.symm hτ hw hw₀
  obtain ⟨H, hH, h⟩ := weighted_parameter hD A L
  obtain ⟨d, m, hc⟩ := RatioLog.exists_bounded hc
  let G := (1+d+m:ℕ)
  let R := (G:ℝ)*H
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (by unfold G; omega)) hH
  let U := (e:ℝ)*((B:ℝ)*R^p+12*R)
  obtain ⟨l, hl'⟩ := exists_nat_ge (U+1)
  refine ⟨max (p+1) l, ?_⟩
  filter_upwards [hl, (hx.shift 768).large.eventually (eventually_ge_atTop 768)] with r hl hu
  intro K _ y β N hx hy hb ht hw hv hN hxy ho
  obtain ⟨z, M, hz, hM, hx', hy', ha, hb', he⟩ := hl hN (ht ▸ hxy)
  have hx₁ : Delta.J z = X r := add_right_cancel hx'
  have hy₁ : Delta.J (frac M z) = y := add_right_cancel (hy'.trans ht)
  obtain ⟨k, hk, hq, hn⟩ := h K hN hM hz (hx' ▸ ho) (hx₁ ▸ hx) (hy₁ ▸ hy) hb (by rwa [hx₁, hy₁])
  have hk' : (k:ℝ) ≤ H*cost K N := by rwa [mul_assoc] at hk
  have hq' : RatioLog.Bounded ((N:ℂ)^12*slash M z*(c*β)) (G*k) (G*k) := by
    rw [mul_left_comm _ c]
    exact (hc.mul hq).mono (Nat.mul_le_mul_right k (by unfold G; omega))
      (by unfold G; rw [add_mul, add_mul, one_mul]; have := Nat.le_mul_of_pos_right m hq.pos; omega)
  have hk'' : (↑(G*k):ℝ) ≤ R*cost K N := by
    rw [Nat.cast_mul, show R = (G:ℝ)*H from rfl, mul_assoc]
    exact mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg _)
  have hN' : L*N ≤ (2:ℝ)^(G*k) := hn.trans (pow_le_pow_right₀ (by norm_num)
    (Nat.le_mul_of_pos_left _ (by unfold G; omega)))
  have hh : X r+768 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hu)
  rw [hw, mul_div_cancel_right₀ _ hh] at he
  have hcol : M 0 0 ≠ 0 ∨ M 1 0 ≠ 0 := by
    by_contra! hf
    rw [Matrix.det_fin_two, hf.1, hf.2, zero_mul, mul_zero, sub_zero] at hM
    omega
  have hg := hs _ _ hq' (M 0 0) (M 1 0) (by exact_mod_cast ha.trans hN') (by exact_mod_cast hb'.trans hN') hcol
  have hv := cost_one K hN
  have hb : Real.log ‖X r+768‖ ≤ U*(cost K N)^(p+1) :=
    log_estimate B p e (G*k) (norm_pos_iff.mpr hh) hR hv hk'' hg.le
      (he.trans (pow_le_pow_left₀ (by positivity) hN' _))
  have he : max ‖X r‖ 1 ≤ 2*‖X r+768‖ := by
    have ht := norm_sub_le (X r+768) (768:ℂ)
    rw [add_sub_cancel_right] at ht
    norm_num at ht
    exact max_le (by linarith) (by linarith)
  have hg := Real.log_le_log (zero_lt_one.trans_le (le_max_right ..)) he
  rw [Real.log_mul two_ne_zero (norm_ne_zero_iff.mpr hh)] at hg
  have hi : 1 ≤ (cost K N)^(p+1) := one_le_pow₀ hv
  calc
    _ ≤ (U+1)*(cost K N)^(p+1) := by
      linarith only [hb, hg, hi, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    _ ≤ _ := mul_le_mul (hl'.trans (Nat.cast_le.mpr (le_max_right ..)))
      (pow_le_pow_right₀ hv (le_max_left ..)) (by positivity) (Nat.cast_nonneg _)

end
end ZilberPink.Legendre.CM.Node.HeckeTarget

/-!
## A plane equation in one invariant and a reciprocal

At a pole of the first invariant, the reciprocal has the same
pole order. Their leading ratio is algebraic whenever algebraic
pairs satisfying the equation approach the pole. The Hecke
condition always involves the original invariants.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget
open Filter Set Coordinates ModelObj TriangleCusp Pole
noncomputable section

private def MixedArch (s : ℂ) (D : ℕ) (A : ℝ) (k : ℕ) (x v : ℂ) : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (y : ℂ) (N : ℕ),
    x ∈ K → y ∈ K → s ∈ K → v = (y-s)⁻¹ → Weights D A x y (y-s) →
    0 < N → Correspondence N (x+768) (y+768) → x+768 ∉ Andre.singular →
    Real.log (max ‖x‖ 1) ≤ k*(cost K N)^k

variable {D : ℕ} {A : ℝ} {s : ℂ}

private theorem MixedArch.mono {k l : ℕ} {x v : ℂ}
    (h : MixedArch s D A k x v) (hk : k ≤ l) : MixedArch s D A l x v := by
  intro K _ y N hx hy hs hv hw hn hm ho
  have hc := cost_one K hn
  exact (h K y N hx hy hs hv hw hn hm ho).trans (mul_le_mul (Nat.cast_le.mpr hk)
    (pow_le_pow_right₀ hc hk) (pow_nonneg (zero_le_one.trans hc) _) (Nat.cast_nonneg _))

private theorem mixed_bounded (L : ℝ) : ∃ k, ∀ x v, ‖x‖ ≤ L → MixedArch s D A k x v := by
  obtain ⟨k, hk⟩ := exists_nat_ge (max L 1)
  refine ⟨k, fun x v h K _ y N _ _ _ _ _ hn _ _ => ?_⟩
  exact (Real.log_le_self (zero_le_one.trans (le_max_right ..))).trans
    (((max_le_max_right 1 h).trans hk).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (cost_one K hn))))

private theorem mixed_pole {X V : ℂ → ℂ} {n : ℕ} {a b : ℂ}
    (hx : HasPole X n a) (hv : HasPole V n b) (hc : IsAlgebraic ℚ (b/a))
    (hs : IsAlgebraic ℚ s) (hD : 0 < D) (A : ℝ) :
    ∃ k, ∀ᶠ r in edge, MixedArch s D A k (X r) (V r) := by
  obtain ⟨hn, ha, P, hP, hP₀, hp⟩ := hx.shift 768
  obtain ⟨_, hb, Q, hQ, hQ₀, hq⟩ := hv
  let T := fun r : ℂ => r^n/Q r+s+768
  let W := fun r : ℂ => (b/a)*(P r/Q r)
  have hq₀ : Q 0 ≠ 0 := hQ₀.trans_ne hb
  have ht : AnalyticAt ℂ T 0 :=
    (((analyticAt_id.pow n).div hQ hq₀).add analyticAt_const).add analyticAt_const
  have hη : IsAlgebraic ℚ (T 0) := by
    simp only [T, zero_pow hn.ne', zero_div, zero_add]
    exact hs.add (mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).natCast_mem 768))
  have hw : AnalyticAt ℂ W 0 := analyticAt_const.mul (hP.div hQ hq₀)
  have hw₀ : W 0 = 1 := by unfold W; rw [hP₀, hQ₀]; field_simp
  obtain ⟨k, hk⟩ := mixed_limit hx ht (algebraic_measure hη) hw hw₀ hc hD A
  refine ⟨k, ?_⟩
  filter_upwards [hp, hq, hk, self_mem_nhdsWithin] with r hp hq hk hr
  intro K _ y N hx hy hs hv hw hn hm ho
  have hr' : r^n ≠ 0 := pow_ne_zero n hr
  have ht : T r = y+768 := by
    unfold T
    rw [hq, hv, div_eq_mul_inv, mul_inv_rev, inv_inv, ←mul_assoc, mul_inv_cancel₀ hr', one_mul, sub_add_cancel]
  have he : W r = (b/a)*(y-s)*(X r+768) := by
    unfold W
    rw [hp, hq, hv, mul_div_mul_right _ _ hr', div_inv_eq_mul]
    ring
  exact hk K y (y-s) N hx hy (K.sub_mem hy hs) ht he hw hn hm ho

private theorem plane_ratio {X V : ℂ → ℂ} {n : ℕ} {a b : ℂ} (hx : HasPole X n a) (hv : HasPole V n b)
    (F : MvPolynomial (Fin 2) Coeff) (hF : F ≠ 0)
    (h : ∃ᶠ r in edge, IsAlgebraic ℚ (X r) ∧ IsAlgebraic ℚ (V r) ∧ MvPolynomial.aeval ![X r, V r] F = 0) :
    IsAlgebraic ℚ (b/a) := by
  open Polynomial Polynomial.Bivariate in
  let P := MvPolynomial.map (algebraMap Coeff ℂ) F
  have hP : P ≠ 0 := by
    simpa only [map_zero] using (MvPolynomial.map_injective _ (algebraMap Coeff ℂ).injective).ne hF
  let φ := (equivMvPolynomial ℂ).symm
  apply hv.algebraic_ratio hx (P := φ P) (by simpa only [map_zero] using φ.injective.ne hP)
  refine h.mono fun r hr => ⟨hr.2.1, hr.1, ?_⟩
  have he : (aevalAeval (X r) (V r)).comp φ.toAlgHom = MvPolynomial.aeval ![X r, V r] := by
    ext i
    fin_cases i <;> simp [φ]
  have hh : MvPolynomial.eval ![X r, V r] P = 0 := by
    rw [show P = MvPolynomial.map (algebraMap Coeff ℂ) F from rfl, MvPolynomial.eval_map]
    exact hr.2.2
  rw [AtInfinity.value, eval₂_evalRingHom, ←coe_aevalAeval_eq_evalEval]
  exact (DFunLike.congr_fun he P).trans hh

private theorem curve_mixed {Z : Subvariety (target 2).X} (hd : sdim Z ≤ 1)
    (F : MvPolynomial (Fin 2) Coeff) (hF : F ≠ 0) (hs : IsAlgebraic ℚ s) (hD : 0 < D) (A L M : ℝ) :
    ∃ k, ∀ x v : ℂ, into ![x+768, v+768] ∈ (Z : Set _) →
      IsAlgebraic ℚ x → IsAlgebraic ℚ v → MvPolynomial.aeval ![x, v] F = 0 →
      ‖x‖ ≤ L*max ‖v‖ 1 → ‖v‖ ≤ M*max ‖x‖ 1 → MixedArch s D A k x v := by
  let good := fun x v : ℂ => (IsAlgebraic ℚ x ∧ IsAlgebraic ℚ v ∧ MvPolynomial.aeval ![x, v] F = 0) ∧
    ‖x‖ ≤ L*max ‖v‖ 1 ∧ ‖v‖ ≤ M*max ‖x‖ 1
  let S := fun k => {w | good (Pole.shifted w 0) (Pole.shifted w 1) →
    MixedArch s D A k (Pole.shifted w 0) (Pole.shifted w 1)}
  have hm : Monotone S := fun i j h w hw he => (hw he).mono h
  have hp (w : (target 2).X) : ∃ k, w ∈ S k := by
    obtain ⟨k, h⟩ := mixed_bounded (s := s) (D := D) (A := A) ‖Pole.shifted w 0‖
    exact ⟨k, fun _ => h _ _ le_rfl⟩
  have he (g : ℂ → (target 2).X) (_ : ∀ t, g t ∈ (Z : Set _))
      (hg : (target 2).M.MeromorphicCurveAt g 0) : ∃ k, ∀ᶠ t in edge, g t ∈ S k := by
    let u := fun i t => Pole.shifted (g t) i
    have hu (i : Fin 2) : MeromorphicAt (u i) 0 :=
      (hg.chart (0:Fin 3) i.succ).sub (MeromorphicAt.const _ _)
    by_cases h : ∃ᶠ r in edge, good (u 0 r) (u 1 r)
    swap
    · exact ⟨0, (not_frequently.mp h).mono fun _ hh hg => (hh hg).elim⟩
    rcases bounded_or_pole (hu 0) with ⟨T, hT⟩|⟨n, a, ha⟩
    · obtain ⟨k, h⟩ := mixed_bounded (s := s) (D := D) (A := A) T
      exact ⟨k, hT.mono fun _ ht _ => h _ _ ht⟩
    obtain ⟨b, hb⟩ := ha.transfer (hu 1) (h.mono fun _ h => h.2)
    have hc := plane_ratio ha hb F hF (h.mono fun _ h => h.1)
    obtain ⟨k, hk⟩ := mixed_pole ha hb hc hs hD A
    exact ⟨k, hk.mono fun _ h _ => h⟩
  obtain ⟨k, hk⟩ := BranchBounds.curve (A := target 2) hm hp he hd
  refine ⟨k, fun x v h hx hv hf h₁ h₂ => ?_⟩
  have hh := hk h
  change good _ _ → MixedArch _ _ _ _ _ _ at hh
  rw [shifted_into] at hh
  exact hh ⟨⟨hx, hv, hf⟩, h₁, h₂⟩

theorem plane_reciprocal_archimedean (F : MvPolynomial (Fin 2) Coeff) {d : ℕ}
    (hf : PureTerms F d) (hs : IsAlgebraic ℚ s) (hD : 0 < D) (A : ℝ) :
    ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y : K) {N : ℕ},
      0 < N → MvPolynomial.aeval ![(x:ℂ), ((y:ℂ)-s)⁻¹] F = 0 → Weights D A x y ((y:ℂ)-s) →
      Correspondence N ((x:ℂ)+768) ((y:ℂ)+768) → (x:ℂ)+768 ∉ Andre.singular →
      Real.log (max ‖(x:ℂ)‖ 1) ≤ C*((Module.finrank ℚ K:ℝ)*(1+Real.log N))^e := by
  have hF : F ≠ 0 := fun h => hf.first (by rw [h, MvPolynomial.coeff_zero])
  obtain ⟨L, hL⟩ := extreme_bound F 0 1 (by decide) hf.positive hf.degree_le hf.first
  obtain ⟨M, hM⟩ := extreme_bound F 1 0 (by decide) hf.positive hf.degree_le hf.second
  have hn : ∃ x y : ℂ, MvPolynomial.aeval ![x, y] F ≠ 0 := by
    refine ⟨(↑(|L|+1) : ℂ), 0, fun hz => ?_⟩
    have hv := hL _ hz
    change ‖(↑(|L|+1) : ℂ)‖ ≤ L * max ‖(0 : ℂ)‖ 1 at hv
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |L|+1),
      norm_zero, max_eq_right zero_le_one, mul_one] at hv
    exact (lt_of_le_of_lt (le_abs_self L) (lt_add_one _)).not_ge hv
  obtain ⟨T, hT, h⟩ := proper_plane_cover F hn
  have hdim (Z : ↥T) : sdim Z.val ≤ 1 := by
    have ht := sdim_strictMono (target 2).smooth.1 (hT _ Z.property)
    rw [show sdim (whole (target 2).X) = 2 from AffinePrincipal.dimension _ _] at ht
    omega
  choose k hk using fun Z : ↥T => curve_mixed (hdim Z) F hF hs hD A L M
  obtain ⟨e, he⟩ := Finite.exists_le k
  let E := IntermediateField.adjoin ℚ {s}
  have : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional hs.isIntegral
  let C := (e:ℝ)*(Module.finrank ℚ E:ℝ)^e
  refine ⟨max 1 C, e, le_max_left .., fun K _ x y {N} hN hf hw hm ho => ?_⟩
  obtain ⟨Z, hZ, hxy⟩ := h _ _ hf
  have ha (z : K) : IsAlgebraic ℚ (z:ℂ) := ((IsIntegral.of_finite ℚ z).map K.val).isAlgebraic
  have hh := (hk ⟨Z, hZ⟩ _ _ hxy (ha x) ((ha y).sub hs).inv hf (hL _ hf) (hM _ hf)).mono (he _)
  let U := E ⊔ K
  have : NumberField U := NumberField.of_module_finite ℚ U
  have hK : K ≤ U := le_sup_right
  have hE : s ∈ U := (show E ≤ U from le_sup_left) (IntermediateField.mem_adjoin_simple_self ℚ _)
  have ht : cost U N ≤ (Module.finrank ℚ E:ℝ)*cost K N := by
    unfold cost
    rw [←mul_assoc, ←Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (IntermediateField.finrank_sup_le E K))
      (by have := Real.log_nonneg (Nat.one_le_cast.mpr hN : (1:ℝ) ≤ N); positivity)
  calc
    _ ≤ e*(cost U N)^e := hh U y N (hK x.property) (hK y.property) hE rfl hw hN hm ho
    _ ≤ e*((Module.finrank ℚ E:ℝ)*cost K N)^e := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (cost_one U hN)) ht _) (Nat.cast_nonneg _)
    _ = C*(cost K N)^e := by rw [mul_pow, ←mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg (zero_le_one.trans (cost_one K hN)) _)

end
end ZilberPink.Legendre.CM.Node.HeckeTarget
