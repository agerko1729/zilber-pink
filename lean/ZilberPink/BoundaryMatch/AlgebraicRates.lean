import ZilberPink.HeckeRatio.AtInfinity
import ZilberPink.PoleCurve.Parameter

/-!
# Algebraic limits and their rates on a curve

A nonzero bivariate equation controls powers of the distance to a
finite limit. For projective ratios choose the bounded affine chart.
The finite orbit of the equation permits varying the embedding.
At simultaneous poles a pair of positive powers gives a nonzero
algebraic limiting ratio along an ultrafilter.
-/

/-! ## Separation of a moving scalar from an algebraic limit -/

namespace ZilberPink.Legendre.CM.PoleLimits

open Set Coordinates Filter Topology Polynomial Node.HeckeTarget
open private remove_power plane_value from ZilberPink.PoleCurve.Parameter
noncomputable section

variable {I : Type} {l : Filter I} [l.NeBot] {s f : I → ℂ} {a : ℂ}

/-- Powers absorb both the multiplicity of the root and the constant
in the local estimate. The equation only needs to hold eventually. -/
theorem algebraic_rate {P : Polynomial (Polynomial Coeff)} (hP : P ≠ 0)
    (he : ∀ᶠ i in l, planeValue P (f i) (s i) = 0)
    (hs : Tendsto s l (𝓝 0)) (hn : ∀ᶠ i in l, s i ≠ 0) (hf : Tendsto f l (𝓝 a)) :
    IsAlgebraic ℚ a ∧ ∃ n : ℕ, 0 < n ∧ ∀ᶠ i in l, ‖f i - a‖ ^ n ≤ ‖s i‖ := by
  obtain ⟨Q, hQ, heq⟩ := remove_power hP
  have hz : ∀ᶠ i in l, planeValue Q (f i) (s i) = 0 := by
    filter_upwards [he, hn] with i hi hsi
    exact heq _ _ hsi hi
  have ht := ((continuous_planeValue Q).tendsto (a, 0)).comp (hf.prodMk_nhds hs)
  have ha : planeValue Q a 0 = 0 := tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds hz
  rw [planeValue, eval₂_at_zero] at ha
  constructor
  · by_contra h
    exact Transcendental.algebraicClosure h ⟨_, hQ, ha⟩
  let p := (Q.coeff 0).map (algebraMap Coeff ℂ)
  have hp : p ≠ 0 := map_ne_zero hQ
  let n := p.rootMultiplicity a
  obtain ⟨q, hq, hq'⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  have hva : q.eval a ≠ 0 := fun h => hq' (dvd_iff_isRoot.mpr h)
  have hv : Tendsto (fun i => ‖q.eval (f i)‖) l (𝓝 ‖q.eval a‖) :=
    ((q.continuous.tendsto a).comp hf).norm
  have hd : Tendsto (fun i => ‖f i - a‖ * ‖planeValue Q.divX (f i) (s i)‖) l (𝓝 0) := by
    simpa using ((hf.sub_const a).norm.mul
      (((continuous_planeValue Q.divX).tendsto (a, 0)).comp (hf.prodMk_nhds hs)).norm)
  refine ⟨n+1, Nat.succ_pos _, ?_⟩
  filter_upwards [hz, hd.eventually_lt hv (norm_pos_iff.mpr hva)] with i hi hlt
  have he' : planeValue Q.divX (f i) (s i) * s i + (f i - a)^n * q.eval (f i) = 0 := by
    rw [planeValue, ←divX_mul_X_add Q, eval₂_add, eval₂_mul, eval₂_X, eval₂_C] at hi
    have hr : baseEval (f i) (Q.coeff 0) = p.eval (f i) := (eval_map ..).symm
    rwa [hr, hq, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hi
  have he'' := congrArg norm (eq_neg_of_add_eq_zero_left he')
  simp only [norm_neg, norm_mul, norm_pow] at he''
  apply le_of_mul_le_mul_right _ (lt_of_le_of_lt (by positivity) hlt)
  rw [pow_succ, mul_right_comm, ←he'']
  simpa [mul_comm, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left hlt.le (norm_nonneg (s i))

end
end ZilberPink.Legendre.CM.PoleLimits

namespace ZilberPink.Legendre.CM.PoleLimits
open Set Coordinates Filter Topology Polynomial Node.HeckeTarget
open private plane_value from ZilberPink.PoleCurve.Parameter
open private finite_equations map_plane from ZilberPink.HeckeRatio.AtInfinity
noncomputable section

variable {I : Type} {l : Filter I} {f s : I → ℂ}

def Related (l : Filter I) (f s : I → ℂ) : Prop :=
  ∃ F : MvPolynomial (Fin 2) Coeff, F ≠ 0 ∧ ∀ᶠ i in l, MvPolynomial.aeval ![f i, s i] F = 0

theorem Related.rate (h : Related l f s) [l.NeBot] {a : ℂ}
    (hs : Tendsto s l (𝓝 0)) (hn : ∀ᶠ i in l, s i ≠ 0) (hf : Tendsto f l (𝓝 a)) :
    IsAlgebraic ℚ a ∧ ∃ n : ℕ, 0 < n ∧ ∀ᶠ i in l, ‖f i - a‖ ^ n ≤ ‖s i‖ := by
  obtain ⟨F, hF, he⟩ := h
  let P := (Bivariate.equivMvPolynomial Coeff).symm F
  exact algebraic_rate (P := P) (by simpa [P] using hF)
    (he.mono fun i hi => (plane_value F _ _).trans hi) hs hn hf

theorem Related.swap (h : Related l f s) : Related l s f := by
  obtain ⟨F, hF, he⟩ := h
  let τ := Equiv.swap (0 : Fin 2) 1
  let φ := MvPolynomial.renameEquiv Coeff τ
  refine ⟨φ F, by simpa using hF, he.mono fun i hi => ?_⟩
  have heq : ![s i, f i] ∘ τ = ![f i, s i] := by funext j; fin_cases j <;> simp [τ]
  simpa [φ, MvPolynomial.aeval_rename, heq] using hi

theorem Related.inv_right (h : Related l f s) (hn : ∀ᶠ i in l, s i ≠ 0) :
    Related l f (fun i => (s i)⁻¹) := by
  obtain ⟨F, hF, he⟩ := h
  let φ := Bivariate.equivMvPolynomial Coeff
  let P := φ.symm F
  have hp : P ≠ 0 := by simpa [P] using hF
  refine ⟨φ P.reverse, by simpa using (mt reverse_eq_zero.mp hp), ?_⟩
  filter_upwards [he, hn] with i hi hn
  rw [←plane_value, AlgEquiv.symm_apply_apply]
  letI := invertibleOfNonzero hn
  rw [planeValue, ←invOf_eq_inv, eval₂_reverse_eq_zero_iff]
  exact (plane_value F _ _).trans hi

variable (U : Ultrafilter I) (σ : I → ℂ ≃+* ℂ)

theorem fixed_algebraic {a : ℂ} (ha : IsAlgebraic ℚ a) :
    ∃ τ : ℂ ≃+* ℂ, ∀ᶠ i in (U : Filter I), σ i a = τ a := by
  let S := range fun τ : ℂ ≃+* ℂ => τ a
  have : Finite S := (finite_conjugates ha).to_subtype
  have h : ∀ᶠ i in (U : Filter I), ∃ x : S, σ i a = x.val :=
    Eventually.of_forall fun i => ⟨⟨_, mem_range_self (σ i)⟩, rfl⟩
  obtain ⟨⟨_, τ, rfl⟩, hh⟩ := Ultrafilter.eventually_exists_iff.mp h
  exact ⟨τ, hh⟩

theorem Related.conjugate (h : Related U f s) :
    Related U (fun i => σ i (f i)) (fun i => σ i (s i)) := by
  obtain ⟨F, hF, he⟩ := h
  let S := range fun τ : ℂ ≃+* ℂ => MvPolynomial.map (restrictAut τ) F
  have : Finite S := (finite_equations F).to_subtype
  have hx : ∀ᶠ i in (U : Filter I), ∃ G : S, MvPolynomial.map (restrictAut (σ i)) F = G.val :=
    Eventually.of_forall fun i => ⟨⟨_, mem_range_self (σ i)⟩, rfl⟩
  obtain ⟨⟨_, τ, rfl⟩, hh⟩ := Ultrafilter.eventually_exists_iff.mp hx
  refine ⟨MvPolynomial.map (restrictAut τ) F, ?_, ?_⟩
  · rw [← MvPolynomial.support_nonempty, MvPolynomial.support_map_of_injective F (restrictAut τ).injective]
    exact MvPolynomial.support_nonempty.mpr hF
  filter_upwards [hh, he] with i hi he
  change MvPolynomial.map (restrictAut (σ i)) F = MvPolynomial.map (restrictAut τ) F at hi
  rw [← hi, map_plane, he, map_zero]

end
end ZilberPink.Legendre.CM.PoleLimits

namespace ZilberPink.Legendre.CM.PoleLimits
open Set Filter Topology
noncomputable section

variable {I : Type} {l : Filter I} {a f g : I → ℝ}

/-- Faster than any reciprocal exponential of polynomial cost. -/
def Rapid (l : Filter I) (a f : I → ℝ) : Prop :=
  ∀ (C : ℝ) (k : ℕ), Tendsto (fun i => Real.exp (C * a i ^ k) * f i) l (𝓝 0)

namespace Rapid

theorem limit (h : Rapid l a f) : Tendsto f l (𝓝 0) := by simpa using h 0 0

theorem add (h : Rapid l a f) (hg : Rapid l a g) : Rapid l a (fun i => f i + g i) := by
  intro C k
  simpa only [mul_add, add_zero] using (h C k).add (hg C k)

theorem max (h : Rapid l a f) (hg : Rapid l a g) : Rapid l a (fun i => max (f i) (g i)) := by
  intro C k
  simpa only [mul_max_of_nonneg _ _ (Real.exp_nonneg _), max_self] using (h C k).max (hg C k)

theorem scale (h : Rapid l a f) (B : ℝ) : Rapid l a (fun i => B * f i) := by
  intro C k
  simpa only [mul_left_comm, mul_zero] using (h C k).const_mul B

theorem mono (h : Rapid l a g) (hf : ∀ᶠ i in l, 0 ≤ f i) (he : ∀ᶠ i in l, f i ≤ g i) :
    Rapid l a f := by
  intro C k
  exact squeeze_zero' (hf.mono fun i hi => mul_nonneg (Real.exp_nonneg _) hi)
    (he.mono fun i hi => mul_le_mul_of_nonneg_left hi (Real.exp_nonneg _)) (h C k)

theorem of_power (h : Rapid l a g) {n : ℕ} (_hn : 0 < n)
    (hf : ∀ᶠ i in l, 0 ≤ f i) (he : ∀ᶠ i in l, (f i)^n ≤ g i) : Rapid l a f := by
  intro C k
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hf, he, (h (n*C) k).eventually (gt_mem_nhds (pow_pos hε n))] with i hi hpow hg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) hi)]
  by_contra! hr
  have hh := pow_le_pow_left₀ hε.le hr n
  rw [mul_pow, ←Real.exp_nat_mul, ←mul_assoc] at hh
  exact hg.not_ge (hh.trans (mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)))

end Rapid

/-- Failure of every exponential bound produces a sequence whose
reciprocal tends to zero at every fixed exponential scale. -/
theorem rapid_sequence (a t : ℕ → ℝ) (ha : ∀ i, 1 ≤ a i)
    (ht : ∀ i, Real.exp (i * a i ^ i) < t i) : Rapid atTop a (fun i => (t i)⁻¹) := by
  intro C k
  have hd : Tendsto (fun i : ℕ => Real.exp (C - (i:ℝ))) atTop (𝓝 0) :=
    by
      apply Real.tendsto_exp_atBot.comp
      refine tendsto_atBot.mpr fun B => ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (C-B))] with i hi
      linarith
  apply squeeze_zero' (Eventually.of_forall fun i =>
    mul_nonneg (Real.exp_nonneg _) (inv_nonneg.mpr ((Real.exp_pos _).trans (ht i)).le)) _ hd
  filter_upwards [eventually_ge_atTop k, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)] with i hik hi
  have hpow := pow_le_pow_right₀ (ha i) hik
  have hl := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α := ℝ) i)
  have hr := le_mul_of_one_le_right (sub_nonneg.mpr hi) (one_le_pow₀ (ha i) (n:=k))
  calc
    _ ≤ Real.exp (C * a i ^ k) * (Real.exp (i * a i ^ i))⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) (ht i).le) (Real.exp_nonneg _)
    _ = Real.exp (C * a i ^ k - i * a i ^ i) := by rw [Real.exp_sub, div_eq_mul_inv]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hl, hr])

end
end ZilberPink.Legendre.CM.PoleLimits

/-! ## Projective limits of scalar functions on arithmetic curves -/

namespace ZilberPink.Legendre.CM.PoleLimits
open Set Filter Topology Node.HeckeTarget
noncomputable section

variable {I : Type} {U : Ultrafilter I} {a : I → ℝ} {s u v : I → ℂ}

theorem bounded_limit {f : I → ℂ} {C : ℝ} (h : ∀ᶠ i in (U : Filter I), ‖f i‖ ≤ C) :
    ∃ b : ℂ, Tendsto f U (𝓝 b) := by
  have ht : ∀ᶠ i in (U : Filter I), f i ∈ Metric.closedBall 0 C := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using h
  obtain ⟨b, _, hb⟩ := (isCompact_closedBall (0:ℂ) C).ultrafilter_le_nhds (U.map f)
    (le_principal_iff.mpr ht)
  exact ⟨b, hb⟩

private theorem affine_rate (h : Related U (fun i => u i / v i) s)
    (hs : Rapid U a (fun i => ‖s i‖)) (hn : ∀ᶠ i in (U : Filter I), s i ≠ 0)
    (hv : ∀ᶠ i in (U : Filter I), v i ≠ 0) (he : ∀ᶠ i in (U : Filter I), ‖u i‖ ≤ ‖v i‖) :
    ∃ B : ℂ, IsAlgebraic ℚ B ∧ Rapid U a (fun i => ‖u i - B*v i‖ / max ‖u i‖ ‖v i‖) := by
  have hb : ∀ᶠ i in (U : Filter I), ‖u i / v i‖ ≤ 1 := by
    filter_upwards [hv, he] with i hi hle
    rw [norm_div, div_le_one (norm_pos_iff.mpr hi)]
    exact hle
  obtain ⟨B, hB⟩ := bounded_limit hb
  obtain ⟨hg, n, hpos, hd⟩ := h.rate (tendsto_zero_iff_norm_tendsto_zero.mpr hs.limit) hn hB
  refine ⟨B, hg, hs.of_power hpos (.of_forall fun i => by positivity) ?_⟩
  filter_upwards [hd, he, hv] with i hi hi' hn
  rwa [max_eq_right hi', ←norm_div, sub_div, mul_div_cancel_right₀ _ hn]

theorem Related.projective_rate (h : Related U (fun i => u i / v i) s)
    (hs : Rapid U a (fun i => ‖s i‖)) (hn : ∀ᶠ i in (U : Filter I), s i ≠ 0)
    (hv : ∀ᶠ i in (U : Filter I), v i ≠ 0) :
    ∃ A B : ℂ, IsAlgebraic ℚ A ∧ IsAlgebraic ℚ B ∧ (A ≠ 0 ∨ B ≠ 0) ∧
      Rapid U a (fun i => ‖A*u i - B*v i‖ / max ‖u i‖ ‖v i‖) := by
  rcases Ultrafilter.eventually_or.mp (Eventually.of_forall (f := (U : Filter I))
    (fun i => le_total ‖u i‖ ‖v i‖)) with he|he
  · obtain ⟨B, hg, hB⟩ := affine_rate h hs hn hv he
    exact ⟨1, B, isAlgebraic_one, hg, .inl one_ne_zero, by simpa using hB⟩
  have hu : ∀ᶠ i in (U : Filter I), u i ≠ 0 := by
    filter_upwards [hv, he] with i hi hh
    exact norm_pos_iff.mp ((norm_pos_iff.mpr hi).trans_le hh)
  have hr : Related U (fun i => v i / u i) s := by
    have hd := (h.swap.inv_right (hu.and hv |>.mono fun _ h => div_ne_zero h.1 h.2)).swap
    simpa only [inv_div] using hd
  obtain ⟨B, hg, hB⟩ := affine_rate hr hs hn hu he
  refine ⟨B, 1, hg, isAlgebraic_one, .inr one_ne_zero, ?_⟩
  simpa only [one_mul, norm_sub_rev, max_comm] using hB

end
end ZilberPink.Legendre.CM.PoleLimits

namespace ZilberPink.Legendre.CM.PoleLimits
open Filter Topology
noncomputable section

variable {I : Type} {U : Ultrafilter I} {a : I → ℝ} {s u v w : I → ℂ}

theorem Related.near_projective (h : Related U (fun i => u i / v i) s)
    (hs : Rapid U a (fun i => ‖s i‖)) (hn : ∀ᶠ i in (U : Filter I), s i ≠ 0)
    (hv : ∀ᶠ i in (U : Filter I), v i ≠ 0)
    (hw : ∀ᶠ i in (U : Filter I), ‖w i - u i‖ ≤ ‖s i‖ * ‖v i‖) :
    ∃ A B : ℂ, IsAlgebraic ℚ A ∧ IsAlgebraic ℚ B ∧ (A ≠ 0 ∨ B ≠ 0) ∧
      ∃ δ : I → ℝ, Rapid U a δ ∧ ∀ᶠ i in (U : Filter I),
        ‖A*w i - B*v i‖ ≤ δ i * max ‖w i‖ ‖v i‖ := by
  obtain ⟨A, B, hA, hB, hab, hd⟩ := h.projective_rate hs hn hv
  let d := fun i => ‖A*u i - B*v i‖ / max ‖u i‖ ‖v i‖
  refine ⟨A, B, hA, hB, hab, fun i => ‖A‖ * ‖s i‖ + 2*d i, (hs.scale _).add (hd.scale _), ?_⟩
  filter_upwards [hv, hw, hs.limit.eventually (gt_mem_nhds zero_lt_one)] with i hi he ht
  let D := max ‖w i‖ ‖v i‖
  have hv' := norm_pos_iff.mpr hi
  have hdu : 0 < max ‖u i‖ ‖v i‖ := hv'.trans_le (le_max_right ..)
  have hdd : 0 ≤ d i := div_nonneg (norm_nonneg _) hdu.le
  have heu : max ‖u i‖ ‖v i‖ ≤ 2*D := by
    have hh := norm_sub_norm_le (u i) (w i)
    rw [norm_sub_rev] at hh
    have hv₁ : ‖v i‖ ≤ D := le_max_right ..
    have hw₁ : ‖w i‖ ≤ D := le_max_left ..
    have he' := he.trans (mul_le_of_le_one_left hv'.le ht.le)
    exact max_le (by linarith) (by linarith)
  have hd₁ : ‖A*u i - B*v i‖ ≤ 2*d i*D := by
    calc
      _ = d i * max ‖u i‖ ‖v i‖ := (div_mul_cancel₀ _ hdu.ne').symm
      _ ≤ d i * (2 * D) := mul_le_mul_of_nonneg_left heu hdd
      _ = _ := by ring
  rw [show A*w i - B*v i = A*(w i-u i)+(A*u i-B*v i) by ring, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ hd₁)
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (norm_nonneg _))) (norm_nonneg _)

end
end ZilberPink.Legendre.CM.PoleLimits

namespace ZilberPink.Legendre.CM.PoleLimits
open Filter Topology
noncomputable section

variable {I : Type} {a f : I → ℝ}

/-- Excluding simultaneous rapid decay along every ultrafilter gives one
exponential bound over the entire index set. -/
theorem uniform_gap (ha : ∀ i, 1 ≤ a i) (hf : ∀ i, 0 < f i)
    (h : ∀ U : Ultrafilter I, ¬ Rapid U a f) :
    ∃ (C : ℝ) (k : ℕ), 1 ≤ C ∧ ∀ i, 1 ≤ Real.exp (C * a i ^ k) * f i := by
  by_contra! he
  have H (n : ℕ) : ∃ i, Real.exp (n * a i ^ n) < (f i)⁻¹ := by
    obtain ⟨i, hi⟩ := he (max n 1) n (le_max_right ..)
    have hp := pow_nonneg (zero_le_one.trans (ha i)) n
    refine ⟨i, ?_⟩
    rw [←one_div, lt_div_iff₀ (hf i)]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left ..) hp)) (hf i).le).trans_lt hi
  choose j hj using H
  have hv : Rapid atTop (a ∘ j) (f ∘ j) := by
    simpa only [Function.comp_def, inv_inv] using
      rapid_sequence (fun n => a (j n)) (fun n => (f (j n))⁻¹) (fun n => ha (j n)) hj
  let U := Ultrafilter.of (atTop : Filter ℕ)
  apply h (U.map j)
  intro C k
  exact tendsto_map'_iff.mpr ((hv C k).mono_left (Ultrafilter.of_le _))

theorem Rapid.near {U : Filter I} (h : Rapid U a f) (C : ℝ) (k : ℕ) :
    ∀ᶠ i in U, f i ≤ ((2:ℝ) * Real.exp (C * a i^k))⁻¹ := by
  filter_upwards [(h C k).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi
  rw [← one_div, le_div_iff₀ (by positivity)]
  linarith only [hi]

end
end ZilberPink.Legendre.CM.PoleLimits

/-! A polynomial relation between two diverging scalar functions gives
a finite set of slopes. An ultrafilter selects one slope, and the
corresponding leading polynomial gives an algebraic power ratio. -/

namespace ZilberPink.Legendre.CM.PoleLimits

open Filter Topology Node.HeckeTarget Polynomial
open private plane_value from ZilberPink.PoleCurve.Parameter
open private coeff_map₂ from ZilberPink.CuspFaceEquation
noncomputable section

variable {I : Type} {U : Ultrafilter I} {f g : I → ℂ}

private theorem Related.bivariate (h : Related U f g) :
    ∃ P : AtInfinity.Bivar, P ≠ 0 ∧ CuspFace.Algebraic P ∧
      ∀ᶠ i in (U : Filter I), AtInfinity.value P (f i) (g i) = 0 := by
  obtain ⟨F, hF, hz⟩ := h.swap
  let Q := (Bivariate.equivMvPolynomial Coeff).symm F
  have hQ : Q ≠ 0 := by simpa [Q] using hF
  let φ := algebraMap Coeff ℂ
  let P := Q.map (mapRingHom φ)
  have hp : P ≠ 0 := by
    intro he
    apply hQ
    ext i j
    have hh := coeff_map₂ φ Q (i, j)
    change CuspFace.coeff P (i, j) = _ at hh
    rw [he] at hh
    simpa [CuspFace.coeff] using hh.symm
  refine ⟨P, hp, fun i => ?_, hz.mono fun i hi => ?_⟩
  · unfold P
    rw [coeff_map₂]
    exact mem_algebraicClosure_iff.mp ((Q.coeff i.1).coeff i.2).property
  have he : (evalRingHom (g i)).comp (mapRingHom φ) = baseEval (g i) :=
    RingHom.ext fun q => eval_map ..
  rw [AtInfinity.value, show P = Q.map (mapRingHom φ) from rfl, eval₂_map, he]
  exact (plane_value F _ _).trans hi

/-- Two simultaneously diverging functions satisfying a nonzero
polynomial relation over the algebraic numbers have positive powers
whose ratio converges along the ultrafilter to a nonzero algebraic number. -/
theorem Related.balance_powers (h : Related U f g)
    (hf : Tendsto (fun i => ‖f i‖) U atTop) (hg : Tendsto (fun i => ‖g i‖) U atTop) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ ∃ R : ℂ, R ≠ 0 ∧ IsAlgebraic ℚ R ∧
      Tendsto (fun i => g i^n / f i^m) U (𝓝 R) := by
  classical
  obtain ⟨P, hP, hA, he⟩ := h.bivariate
  obtain ⟨C, _, hC⟩ := CuspFace.exists_annulus hP
  let H (a : ℕ × ℕ) (i : I) (v : ℂ) : Prop :=
    ∃ t, f i = t^a.2 ∧ g i = v*t^a.1 ∧ CuspFace.Annulus C t v
  have hs : ∀ᶠ i in (U : Filter I), ∃ a : CuspFace.slopes P, ∃ v, H a i v := by
    filter_upwards [hf.eventually (eventually_gt_atTop (Real.exp C)),
      hg.eventually (eventually_gt_atTop (Real.exp C)), he] with i hi hj he
    obtain ⟨a, ha, t, v, hh⟩ := hC _ _ hi hj he
    exact ⟨⟨a, ha⟩, v, t, hh⟩
  obtain ⟨⟨a, ha⟩, hv⟩ := Ultrafilter.eventually_exists_iff.mp hs
  let v := fun i => if h : ∃ b, H a i b then h.choose else 0
  have hv' : ∀ᶠ i in (U : Filter I), H a i (v i) := hv.mono fun i hi => by
    rw [show v i = hi.choose from dif_pos hi]
    exact hi.choose_spec
  obtain ⟨b, hb⟩ := bounded_limit (hv'.mono fun i hi => hi.choose_spec.2.2.upper)
  have hn : b ≠ 0 := norm_pos_iff.mp ((Real.exp_pos (-C)).trans_le
    (ge_of_tendsto hb.norm (hv'.mono fun i hi => hi.choose_spec.2.2.lower)))
  obtain ⟨hm, hn'⟩ := CuspFace.slopes_pos ha
  let Q := CuspFace.face P a
  have hroot : Q.eval b = 0 := by
    by_contra hr
    let δ := ‖Q.eval b‖/2
    have hd : 0 < δ := half_pos (norm_pos_iff.mpr hr)
    have hvb := ((Q.continuous.tendsto b).comp hb).norm.eventually
      (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hr)))
    obtain ⟨K, _, hK⟩ := CuspFace.upper P a C
    obtain ⟨i, hlarge, hs, hsmall, hi⟩ :=
      ((hf.eventually (eventually_gt_atTop ((K/δ)^a.2))).and (hv'.and (hvb.and he))).exists
    obtain ⟨t, hft, hgt, ht⟩ := hs
    rw [hft, hgt] at hi
    have ht' : ‖t‖ ≤ K/δ := (le_div_iff₀ hd).mpr
      ((mul_le_mul_of_nonneg_left hsmall.le (norm_nonneg _)).trans (hK _ _ ht hi))
    rw [hft, norm_pow] at hlarge
    exact hlarge.not_ge (pow_le_pow_left₀ (norm_nonneg t) ht' _)
  have hb' := hA.face_root a ((mem_roots (CuspFace.face_ne hP hn')).mpr hroot)
  refine ⟨a.1, a.2, hm, hn', b^a.2, pow_ne_zero _ hn, hb'.pow _, (hb.pow _).congr' ?_⟩
  filter_upwards [hv'] with i hi
  obtain ⟨t, hft, hgt, ht⟩ := hi
  have ht' := norm_pos_iff.mp (zero_lt_one.trans_le ht.large)
  rw [hft, hgt, mul_pow, ←pow_mul, ←pow_mul, Nat.mul_comm a.2,
    mul_div_cancel_right₀ _ (pow_ne_zero _ ht')]

end
end ZilberPink.Legendre.CM.PoleLimits
