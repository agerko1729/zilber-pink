import ZilberPink.ADAClasses
import ZilberPink.BoundaryCount.Descent

/-!
# Quantitative descent in one degenerating parameter

On strips of bounded width, integral middle Hodge classes of
pairing at most K have norms bounded by a polynomial in K.
At depth greater than a constant times K they are killed by
the monodromy logarithm and have norm at most linear in K.
The neighborhood at the puncture is independent of K.

## Weight estimates with a variable pairing bound

Keep the factor K in the cutoff estimate and in the bounds
on the quotient and the full vector. This makes the depth
of the strip explicit up to a constant depending on the
variation and the width of the strip.
-/

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix DiskMetric NormedSpace WeightDescent FiniteMonodromy
noncomputable section
variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : ℂ → Mat r} {N : Mat r}

namespace Chains
variable (D : Chains N)

private theorem cutoff_depth (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K y : ℝ, 1 ≤ K → C*K < y → ∀ v,
      Integral v → D.normSq y v ≤ K → v ∈ D.level 0 := by
  obtain ⟨a,ha,hi⟩ := D.integral_cutoff hr 0
  let C := max 1 (‖a‖^2 * D.totalLength^2)
  have hc : 1 ≤ C := le_max_left ..
  refine ⟨C,hc,fun K y hK hy v hv hb => ?_⟩
  have h₁ := (one_le_mul_of_one_le_of_one_le hc hK).trans_lt hy
  let u := (D.cutoff 0).mulVec v
  have ht := (D.cutoff_bound h₁.le 1 v).trans hb
  rw [_root_.zpow_one,sub_self] at ht
  have he : y * ‖a • u‖^2 < y := calc
    _ = (y * ‖a‖^2) * ‖u‖^2 := by rw [norm_smul,mul_pow,mul_assoc]
    _ ≤ (y * ‖a‖^2) * (D.normSq 1 u * D.totalLength^2) :=
      mul_le_mul_of_nonneg_left (D.norm_squared_le _) (by positivity)
    _ = (‖a‖^2 * D.totalLength^2) * (y * D.normSq 1 u) := by ring
    _ ≤ (‖a‖^2 * D.totalLength^2)*K := mul_le_mul_of_nonneg_left ht (by positivity)
    _ < _ := (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hK)).trans_lt hy
  have hh : ‖a • u‖^2 < 1 := (mul_lt_mul_iff_right₀ (zero_lt_one.trans h₁)).mp (by simpa only [mul_one] using he)
  have hi' := hi v hv
  rw [smul_mulVec] at hi'
  have hz := hi'.eq_zero_of_lt_one (show ‖a • u‖ < 1 by nlinarith only [hh])
  exact (smul_eq_zero.mp hz).resolve_left ha

theorem uniform_estimates (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N) (c : ℂ) :
    ∃ (C : ℝ) (m : ℕ), 1 ≤ C ∧ ∀ K y : ℝ, 1 ≤ K → C*K < y → ∀ v,
      Integral v → D.normSq y v ≤ K →
        v ∈ D.level 0 ∧ ‖(c • D.cutoff (-1)).mulVec v‖ ≤ C*K ∧ ‖v‖ ≤ C*K*(1+y)^m := by
  obtain ⟨b,hb,hh⟩ := D.cutoff_depth hr
  obtain ⟨m,hm⟩ := D.bottom_bound
  let R := 2*D.totalLength
  have hp : 0 ≤ R := mul_nonneg (by norm_num) D.length_nonneg
  let C := max b (max (‖c‖*R) R)
  have hC : 1 ≤ C := hb.trans (le_max_left ..)
  refine ⟨C,m,hC,fun K y hK hy v hv h => ?_⟩
  have h₁ := (one_le_mul_of_one_le_of_one_le hC hK).trans_lt hy
  have h₀ := zero_le_one.trans hK
  refine ⟨hh K y hK ((mul_le_mul_of_nonneg_right (le_max_left ..) h₀).trans_lt hy) v hv h,?_,?_⟩
  · let u := (D.cutoff (-1)).mulVec v
    have hu := (D.cutoff_bound h₁.le 0 v).trans h
    rw [_root_.zpow_zero,one_mul,zero_sub] at hu
    have ht : ‖u‖ ≤ R*K := calc
      _ ≤ (D.normSq 1 u + 1) * D.totalLength := D.norm_bound u
      _ ≤ (K+K) * D.totalLength := mul_le_mul_of_nonneg_right (add_le_add hu hK) D.length_nonneg
      _ = _ := by unfold R;ring
    rw [smul_mulVec,norm_smul]
    exact (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans (by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) h₀)
  have hy' := zero_le_one.trans h₁.le
  have ht := (hm y h₁.le v).trans (mul_le_mul_of_nonneg_left h (pow_nonneg hy' m))
  have ht' := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=m) h₁.le) hK
  calc
    _ ≤ (D.normSq 1 v + 1)*D.totalLength := D.norm_bound v
    _ ≤ (y^m*K + y^m*K)*D.totalLength := mul_le_mul_of_nonneg_right (add_le_add ht ht') D.length_nonneg
    _ = R*K*y^m := by unfold R;ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) h₀)
      (pow_le_pow_left₀ hy' (le_add_of_nonneg_left zero_le_one) m) (pow_nonneg hy' m)
      (mul_nonneg (zero_le_one.trans hC) h₀)
end Chains

theorem Shift.uniform_class_estimates (h : Shift w a Q H (exp N)) (hn : IsNilpotent N)
    (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N) (hw : w = 2*p) (D : Chains N) (R : ℝ) (c : ℂ) :
    ∃ (C : ℝ) (m : ℕ), 1 ≤ C ∧ ∀ K : ℝ, 1 ≤ K → ∀ z : ℂ, C*K < z.im → |z.re| ≤ R →
      ∀ v, Integral v → v ∈ step a (H z) p → (pairing Q v v).re ≤ K →
        v ∈ D.level 0 ∧ ‖(c • D.cutoff (-1)).mulVec v‖ ≤ C*K ∧ ‖v‖ ≤ C*K*(1+z.im)^m := by
  obtain ⟨b,A,hA,ha⟩ := h.norm_comparison hn (hr (starRingAut (R:=ℂ))) D R
  obtain ⟨B,m,hB,hb⟩ := D.uniform_estimates hr c
  let C := max (max 1 b) (B*(1+A))
  have hC : 1 ≤ C := (le_max_left ..).trans (le_max_left ..)
  refine ⟨C,m,hC,fun K hK z hz hR v hv hs hq => ?_⟩
  have hy : C < z.im := (le_mul_of_one_le_right (zero_le_one.trans hC) hK).trans_lt hz
  have hy₀ := (zero_lt_one.trans_le hC).trans hy
  have hy' : b < z.im := ((le_max_right ..).trans (le_max_left ..)).trans_lt hy
  have hl : B*((1+A)*K) ≤ C*K := by
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hK)
  have ht := (ha _ hy' hR v).1
  rw [sq_middle (h.horizontal _ hy₀).1 hw hv.real hs] at ht
  obtain ⟨hu,hj,hv'⟩ := hb _ _ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hA.le) hK)
    (hl.trans_lt hz) v hv (ht.trans ((mul_le_mul_of_nonneg_left hq hA.le).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans hK))))
  exact ⟨hu,hj.trans hl,hv'.trans (mul_le_mul_of_nonneg_right hl (by positivity))⟩

end
end ZilberPink.Coordinates.WeightEstimate

namespace ZilberPink.Coordinates.WeightDescent.Model

open Matrix
noncomputable section

/-- One denominator for N works for all integral quotient maps J. -/
theorem lattice_gap {r : ℕ} (D : Model (Fin r)) {N : Mat r} (hN : D.N = N.mulVecLin)
    (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j ≤ D.d, ∀ v, Integral v → D.J j (D.N v) ≠ 0 → ε ≤ ‖D.J j (D.N v)‖ := by
  classical
  obtain ⟨a,ha,hi⟩ := FixedSpan.clear (v:=N) (fun i j =>
    rational_of_fixed fun σ => congrArg (fun T => T i j) (hr σ))
  have he (v : Vec r) (hv : Integral v) : Integral (a • D.N v) := by
    rw [hN]
    change Integral (a • N.mulVec v)
    rw [←smul_mulVec]
    intro i
    choose u hu using hi i
    choose b hb using hv
    exact ⟨∑ j, u j * b j,by simp [mulVec,dotProduct,hu,hb]⟩
  have hp := norm_pos_iff.mpr ha
  refine ⟨1/‖a‖,by positivity,fun j hj v hv hn => ?_⟩
  have ht := D.integral j hj _ (he v hv)
  rw [map_smul] at ht
  have hu : 1 ≤ ‖a • D.J j (D.N v)‖ := le_of_not_gt fun hh => smul_ne_zero ha hn (ht.eq_zero_of_lt_one hh)
  rw [norm_smul,mul_comm] at hu
  exact (div_le_iff₀ hp).mpr hu

end
end ZilberPink.Coordinates.WeightDescent.Model

/-!
## Uniform smallness of the limiting filtration tests

If the estimate fails, select vectors violating it. They have
polynomial growth, so the limiting tests converge to zero.
For variable pairing bound K, normalize a vector by y/K
before applying the limiting tests. Integrality is unnecessary
for this estimate and is used only later in the descent.
-/

namespace ZilberPink.Coordinates.WeightDescent.Model

open Set Filter LogPolynomial
open scoped Topology
noncomputable section

variable {I α : Type} [Fintype I] (D : Model I) {l : Filter α} {t z : α → ℂ}
    {F : ℂ → (Space I →L[ℂ] Space I)}

private theorem uniform_tests (m n : ℕ) (hF : DifferentiableAt ℂ F 0)
    (hker : ∀ j ≤ D.d, (F 0).toLinearMap.ker ≤ (D.P j).ker) (h : Growth l t z) :
    ∀ᶠ x in l, ∀ u, ‖u‖ ≤ (1+‖z x‖)^n → F (t x) (D.flow m (z x) u) = 0 →
      ∀ j ≤ D.d, ‖D.P j (D.flow m (z x) u)‖ ≤ 1 := by
  classical
  let Bad := fun x (u : Space I) => ‖u‖ ≤ (1+‖z x‖)^n ∧ F (t x) (D.flow m (z x) u) = 0 ∧
    ¬ (∀ j ≤ D.d, ‖D.P j (D.flow m (z x) u)‖ ≤ 1)
  let a := fun x => if e : ∃ u, Bad x u then e.choose else 0
  have ha (x : α) (hx : ∃ u, Bad x u) : Bad x (a x) := by
    simp only [a,dif_pos hx]
    exact hx.choose_spec
  have he : ∀ᶠ x in l, F (t x) (D.flow m (z x) (a x)) = 0 := by
    refine Eventually.of_forall fun x => ?_
    by_cases hx : ∃ u, Bad x u
    · exact (ha x hx).2.1
    simp [a,hx,flow]
  have hb : ∀ᶠ x in l, ‖a x‖ ≤ 2^n * ‖z x‖^n := by
    filter_upwards [h.large.eventually (eventually_ge_atTop 1)] with x hx
    by_cases hy : ∃ u, Bad x u
    · refine (ha x hy).1.trans ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hx]) n
    rw [show a x = 0 from dif_neg hy,norm_zero]
    positivity
  have hp : ∀ᶠ x in l, ∀ j ∈ Finset.range (D.d+1), ‖D.P j (D.flow m (z x) (a x))‖ ≤ 1 := by
    refine (eventually_all_finset _).mpr fun j hj => ?_
    have ht := D.limit_tests hF hker h hb he j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    exact (ht.eventually (Metric.ball_mem_nhds _ zero_lt_one)).mono fun _ h => (by simpa using h.le)
  filter_upwards [hp] with x hp u hu he
  by_contra hn
  exact (ha x ⟨u,hu,he,hn⟩).2.2 (fun j hj => hp j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

omit [Fintype I] in
private theorem smul_flow (m : ℕ) (z a : ℂ) (u : Space I) :
    D.flow m z (a • u) = a • D.flow m z u := by
  simp only [flow,map_smul,Finset.smul_sum,smul_smul,mul_comm]

/-- The same depth works simultaneously for every K>0.
The bound on the vector is allowed to grow with K. -/
theorem linear_tests (m n : ℕ) (hF : DifferentiableAt ℂ F 0)
    (hker : ∀ j ≤ D.d, (F 0).toLinearMap.ker ≤ (D.P j).ker) (h : Growth l t z) :
    ∀ᶠ x in l, ∀ K : ℝ, 0 < K → 0 ≤ (z x).im → ∀ u, ‖u‖ ≤ K*(1+(z x).im)^n →
      F (t x) (D.flow m (z x) u) = 0 →
      ∀ j ≤ D.d, (z x).im * ‖D.P j (D.flow m (z x) u)‖ ≤ K := by
  filter_upwards [D.uniform_tests m (n+1) hF hker h] with x hx K hK hy u hu he j hj
  let a : ℂ := (↑((z x).im/K) : ℂ)
  have ha : ‖a‖ = (z x).im/K := by rw [show a = ((z x).im/K:ℝ) from rfl,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (div_nonneg hy hK.le)]
  have hb : ‖a • u‖ ≤ (1+‖z x‖)^(n+1) := by
    rw [norm_smul,ha,pow_succ']
    calc
      _ ≤ ((z x).im/K)*(K*(1+(z x).im)^n) := mul_le_mul_of_nonneg_left hu (div_nonneg hy hK.le)
      _ = (z x).im*(1+(z x).im)^n := by rw [←mul_assoc,div_mul_cancel₀ _ hK.ne']
      _ ≤ _ := mul_le_mul ((Complex.im_le_norm _).trans (le_add_of_nonneg_left zero_le_one))
        (pow_le_pow_left₀ (by linarith) (add_le_add le_rfl (Complex.im_le_norm _)) n)
        (by positivity) (by positivity)
  have hc := hx (a • u) hb (by rw [D.smul_flow,map_smul,he,smul_zero]) j hj
  rw [D.smul_flow,map_smul,norm_smul,ha,div_mul_eq_mul_div,div_le_one hK] at hc
  exact hc

end
end ZilberPink.Coordinates.WeightDescent.Model

/-!
## Integral Hodge classes at depth linear in the pairing

On a fixed strip, a class of pairing at most K and depth
greater than C K has zero infinitesimal monodromy and norm
at most C K. Both the constant and the neighborhood at the
puncture are independent of K. This statement does not
assert membership in the limiting Hodge filtration.
-/

namespace ZilberPink.Coordinates

open Matrix NormedSpace WeightEstimate WeightDescent HodgeMinors Filter Set
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

namespace WeightEstimate

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : ℂ → Mat r} {N : Mat r}

theorem Shift.linear_classes (h : Shift w a Q H (exp N)) (hn : IsNilpotent N)
    (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N) (hw : w = 2*p) (hf : AnalyticAt ℂ F 0) (hd : (F 0).det ≠ 0)
    (he : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ z, Complex.exp (turn*z) = t →
      ∀ j, step a (phase N z * F t) j = step a (H z) j)
    (hl : ∀ j, MapsTo N.mulVec (step a (F 0) j) (step a (F 0) (j-1))) (R : ℝ)
    {α : Type} {l : Filter α} {t z : α → ℂ} (ht : Tendsto t l (𝓝[≠] 0))
    (hz : ∀ᶠ x in l, Complex.exp (turn*z x) = t x) (hb : ∀ᶠ x in l, |(z x).re| ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ x in l, ∀ K ≥ (1:ℝ), C*K < (z x).im → ∀ v, Integral v →
      v ∈ step a (phase N (z x) * F (t x)) p → (pairing Q v v).re ≤ K →
        N.mulVec v = 0 ∧ ‖v‖ ≤ C*K := by
  obtain ⟨D⟩ := exists_chains hr hn
  obtain ⟨B,hB,hF⟩ := D.exists_limitFlag hr h hn hf hd
    ((axis_zero.eventually he).mono fun n hh => hh (vertical n) rfl)
  have hh := hr (starRingAut (R:=ℂ))
  have hs : SplitLimit.Relations w a (D.gradedForm hr Q) B N D.Y :=
    ⟨hB,⟨hh,D.skew_N hr h hn⟩,⟨D.graded_fixed hh (fun k => map_intCast _ k),D.skew_Y hr⟩,
      D.Y_comm,fun j => hF.lowers j (hl j),hF.preserves⟩
  obtain ⟨A,c,hW,hN,hJ,hP,_⟩ := hs.exists_model D hF.leading hr hl hw
  obtain ⟨C,m,hC,hc⟩ := h.uniform_class_estimates hn hr hw D R c
  obtain ⟨ε,hε,hgap⟩ := A.lattice_gap hN hr
  obtain ⟨L,hL,hdepth⟩ := A.reversed.linear_depth hε
  have ht' := ht.mono_right nhdsWithin_le_nhds
  obtain ⟨hg,_⟩ := LogPolynomial.Growth.of_upper_halfplane (show 0 < 2 * Real.pi by positivity) ht'
    (by simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,turn] using hz) hb
  have hk : ∀ j ≤ A.d, (test a p (F 0)).toLinearMap.ker ≤ (A.P j).ker :=
    fun j _ u hu => hP j u ((test_zero a p hd u).mp hu)
  have hsmall := A.reversed.linear_tests A.d m (analytic_test a p hf hd).differentiableAt hk hg
  have hd' : ∀ᶠ t in 𝓝 0, (F t).det ≠ 0 := hf.continuousAt.eventually
    (continuous_id.matrix_det.continuousAt.eventually_ne hd)
  refine ⟨L*C,one_le_mul_of_one_le_of_one_le hL hC,?_⟩
  filter_upwards [ht.eventually he,hz,hb,hsmall,ht'.eventually hd'] with x he hz hb hsmall hd K hK hy u hu hs hq
  rw [mul_assoc] at hy ⊢
  have hCK := one_le_mul_of_one_le_of_one_le hC hK
  have hp := zero_lt_one.trans_le hCK
  have hy' := (le_mul_of_one_le_left hp.le hL).trans_lt hy
  obtain ⟨hw,hb,hb'⟩ := hc K hK (z x) hy' hb u hu ((he _ hz p) ▸ hs) hq
  rw [←hW] at hw
  have hj : ‖A.J 0 u‖ ≤ C*K := by rw [hJ];exact hb
  have htest := untwist_test a p hd hs
  rw [← A.inverse_flow hN u hw] at htest
  have hdg (j : ℕ) (hj : j ≤ A.d) (hn : A.reversed.J j (A.reversed.N u) ≠ 0) :
      ε ≤ ‖A.reversed.J j (A.reversed.N u)‖ := by
    change A.J j (-(A.N u)) ≠ 0 at hn
    change ε ≤ ‖A.J j (-(A.N u))‖
    rw [map_neg,neg_ne_zero] at hn
    rw [map_neg,norm_neg]
    exact hgap j hj u hu hn
  obtain ⟨hn,hb⟩ := hdepth A.d (C*K) (z x) u hCK hy hw hu.real hj hdg
    (hsmall _ hp (hp.trans hy').le u hb' htest)
  change -(A.N u) = 0 at hn
  rw [hN,neg_eq_zero] at hn
  exact ⟨hn,hb⟩

end WeightEstimate

namespace Variation.LogDisk

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} {V : Variation M d}
    {s : ℂ} {r : ℝ} {f : ℂ → X} {x : X} {T : RationalChange d}
    {F : V.LogDisk s r f x T} {H : ℂ → Mat d} {p : ℤ}

theorem Lift.linear_classes (h : F.Lift H) (hw : V.weight = 2*p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ K ≥ (1:ℝ), C*K < (logCoord t).im → ∀ v, Integral v →
      v ∈ step V.label (F.frame t (logCoord t)) p → (pairing (V.Q x) v v).re ≤ K →
      F.N.mulVec v = 0 ∧ ‖v‖ ≤ C*K := by
  exact h.shift.linear_classes F.nilp F.rational hw F.analytic F.det h.branches h.lowers 1
    (l:=𝓝[≠] (0:ℂ)) (t:=id) (z:=logCoord) tendsto_id
    (eventually_mem_nhdsWithin.mono fun _ ht => exp_turn_logCoord ht) (Eventually.of_forall logCoord_re)

end Variation.LogDisk
end
end ZilberPink.Coordinates

/-!
## Polynomial bounds for the whole strip

If the depth is at most linear in K, the norm comparison and
the bottom-weight bound already give polynomial dependence on K.
At larger depth the linear descent estimate applies.
-/

namespace ZilberPink.Coordinates

open Matrix NormedSpace WeightEstimate WeightDescent HodgeMinors Filter Set
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

namespace WeightEstimate

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : ℂ → Mat r} {N : Mat r}

/-- Across the whole strip the norm is bounded polynomially in
the pairing bound, with no dependence on the height in the strip. -/
theorem Shift.polynomial_classes (h : Shift w a Q H (exp N)) (hn : IsNilpotent N)
    (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N) (hw : w = 2*p) (hf : AnalyticAt ℂ F 0) (hd : (F 0).det ≠ 0)
    (he : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ z, Complex.exp (turn*z) = t →
      ∀ j, step a (phase N z * F t) j = step a (H z) j)
    (hl : ∀ j, MapsTo N.mulVec (step a (F 0) j) (step a (F 0) (j-1))) (R : ℝ)
    {α : Type} {l : Filter α} {t z : α → ℂ} (ht : Tendsto t l (𝓝[≠] 0))
    (hz : ∀ᶠ x in l, Complex.exp (turn*z x) = t x) (hb : ∀ᶠ x in l, |(z x).re| ≤ R) :
    ∃ (C : ℝ) (m : ℕ), 1 ≤ C ∧ ∀ᶠ x in l, ∀ K ≥ (1:ℝ), ∀ v, Integral v →
      v ∈ step a (phase N (z x) * F (t x)) p → (pairing Q v v).re ≤ K → ‖v‖ ≤ C*K^m := by
  obtain ⟨L,hL,hc⟩ := h.linear_classes hn hr hw hf hd he hl R ht hz hb
  obtain ⟨D⟩ := exists_chains hr hn
  obtain ⟨m,hm⟩ := D.bottom_bound
  obtain ⟨b,A,hA,ha⟩ := h.norm_comparison hn (hr (starRingAut (R:=ℂ))) D R
  obtain ⟨_,hy⟩ := LogPolynomial.Growth.of_upper_halfplane (show 0 < 2 * Real.pi by positivity)
    (ht.mono_right nhdsWithin_le_nhds)
    (by simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,turn] using hz) hb
  let C := max L ((L^m*A+1)*D.totalLength)
  have hC : 1 ≤ C := hL.trans (le_max_left ..)
  refine ⟨C,m+1,hC,?_⟩
  filter_upwards [hc,ht.eventually he,hz,hb,hy.eventually (eventually_gt_atTop (max 1 b))]
    with x hc he hz hb hy K hK v hv hs hq
  have h₀ := zero_le_one.trans hK
  have hm' : 1 ≤ K^(m+1) := one_le_pow₀ hK
  by_cases hdeep : L*K < (z x).im
  · have hv' := (hc K hK hdeep v hv hs hq).2
    refine hv'.trans (mul_le_mul (le_max_left ..) ?_ h₀ (zero_le_one.trans hC))
    simpa only [pow_one] using pow_le_pow_right₀ hK (show 1 ≤ m+1 by omega)
  obtain ⟨hy,hy'⟩ := max_lt_iff.mp hy
  have hp := zero_lt_one.trans hy
  have ht := (ha _ hy' hb v).1
  have hs' : v ∈ step a (H (z x)) p := (he _ hz p) ▸ hs
  rw [sq_middle (h.horizontal _ hp).1 hw hv.real hs'] at ht
  have hg : D.normSq 1 v ≤ L^m*A*K^(m+1) := calc
    _ ≤ (z x).im^m * D.normSq (z x).im v := hm _ hy.le v
    _ ≤ (z x).im^m * (A*K) := mul_le_mul_of_nonneg_left
      (ht.trans (mul_le_mul_of_nonneg_left hq hA.le)) (pow_nonneg hp.le _)
    _ ≤ (L*K)^m * (A*K) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hp.le (le_of_not_gt hdeep) _) (mul_nonneg hA.le h₀)
    _ = _ := by rw [mul_pow,pow_succ];ring
  calc
    ‖v‖ ≤ (D.normSq 1 v + 1)*D.totalLength := D.norm_bound v
    _ ≤ (L^m*A*K^(m+1)+K^(m+1))*D.totalLength :=
      mul_le_mul_of_nonneg_right (add_le_add hg hm') D.length_nonneg
    _ = ((L^m*A+1)*D.totalLength)*K^(m+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hm')

end WeightEstimate

namespace Variation.LogDisk

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} {V : Variation M d}
    {s : ℂ} {r : ℝ} {f : ℂ → X} {x : X} {T : RationalChange d}
    {F : V.LogDisk s r f x T} {H : ℂ → Mat d} {p : ℤ}

theorem Lift.polynomial_classes (h : F.Lift H) (hw : V.weight = 2*p) :
    ∃ (C : ℝ) (m : ℕ), 1 ≤ C ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ K ≥ (1:ℝ), ∀ v, Integral v →
      v ∈ step V.label (F.frame t (logCoord t)) p → (pairing (V.Q x) v v).re ≤ K → ‖v‖ ≤ C*K^m := by
  exact h.shift.polynomial_classes F.nilp F.rational hw F.analytic F.det h.branches h.lowers 1
    (l:=𝓝[≠] (0:ℂ)) (t:=id) (z:=logCoord) tendsto_id
    (eventually_mem_nhdsWithin.mono fun _ ht => exp_turn_logCoord ht) (Eventually.of_forall logCoord_re)

end Variation.LogDisk
end
end ZilberPink.Coordinates

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix NormedSpace WeightDescent HodgeMinors Filter Set
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : ℂ → Mat r} {N : Mat r}

/-- In the original holomorphic frame there is one strip
threshold C, independent of the pairing bound K. -/
theorem Shift.strip_bounds (h : Shift w a Q H (exp N)) (hn : IsNilpotent N)
    (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N) (hw : w = 2*p) (hf : AnalyticAt ℂ F 0) (hd : (F 0).det ≠ 0)
    (he : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ z, Complex.exp (turn*z) = t →
      ∀ j, step a (phase N z * F t) j = step a (H z) j)
    (hl : ∀ j, MapsTo N.mulVec (step a (F 0) j) (step a (F 0) (j-1))) (R : ℝ) :
    ∃ (C : ℝ) (m : ℕ), 1 ≤ C ∧ ∀ z : ℂ, C ≤ z.im → |z.re| ≤ R → ∀ K ≥ (1:ℝ), ∀ v,
      Integral v → v ∈ step a (H z) p → (pairing Q v v).re ≤ K →
        ‖v‖ ≤ C*K^m ∧ (C*K < z.im → N.mulVec v = 0 ∧ ‖v‖ ≤ C*K) := by
  let S := {z : ℂ // |z.re| ≤ R}
  let z := fun x : S => x.val
  let t := fun x : S => Complex.exp (turn*z x)
  let l := comap (fun x => (z x).im) atTop
  have hy : Tendsto (fun x => (z x).im) l atTop := tendsto_comap
  have ht : Tendsto t l (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_zero_iff_norm_tendsto_zero.mpr ?_,
      Eventually.of_forall fun _ => Complex.exp_ne_zero _⟩
    have hm := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hy.const_mul_atTop (by positivity : 0 < 2 * Real.pi)))
    simpa [Function.comp_def,t,Complex.norm_exp,turn,Complex.mul_re,Complex.mul_im] using hm
  have hz : ∀ᶠ x in l, Complex.exp (turn*z x) = t x := .of_forall fun _ => rfl
  have hb : ∀ᶠ x in l, |(z x).re| ≤ R := .of_forall fun x => x.property
  obtain ⟨A,hA,ha⟩ := h.linear_classes hn hr hw hf hd he hl R ht hz hb
  obtain ⟨B,m,_,hc⟩ := h.polynomial_classes hn hr hw hf hd he hl R ht hz hb
  obtain ⟨D,hD⟩ := eventually_atTop.mp (eventually_comap.mp (ha.and (hc.and (ht.eventually he))))
  let C := max (max A B) D
  have h₁ : A ≤ C := (le_max_left ..).trans (le_max_left ..)
  have h₂ : B ≤ C := (le_max_right ..).trans (le_max_left ..)
  refine ⟨C,m,hA.trans h₁,fun u hu hu' K hK v hv hm hq => ?_⟩
  obtain ⟨ha,hb,he⟩ := hD u.im ((le_max_right ..).trans hu) ⟨u,hu'⟩ rfl
  rw [← he u rfl p] at hm
  refine ⟨(hb K hK v hv hm hq).trans (mul_le_mul_of_nonneg_right h₂ (by positivity)),fun hdeep => ?_⟩
  have h₃ := mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans hK)
  obtain ⟨hn,ht⟩ := ha K hK (h₃.trans_lt hdeep) v hv hm hq
  exact ⟨hn,ht.trans h₃⟩

end
end ZilberPink.Coordinates.WeightEstimate
