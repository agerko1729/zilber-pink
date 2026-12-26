import ZilberPink.RiemannCoverInterpolation
import ZilberPink.RiemannCoverSeparator

/-!
# Uniform interpolation on finite covers

A disk at the test point controls the cost of separating one sheet. The growth
bound depends on the puncture count, size and available disk radius.
-/

namespace ZilberPink.RiemannCover
open Function Set Filter MeasureTheory Energy
open scoped Topology ContDiff
noncomputable section

private theorem bounded_solution {E V : Type} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (L : E →ₗ[ℂ] V) (M : E →ₗ[ℂ] ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖M x‖ ≤ C * ‖L x‖) :
    ∃ S : V →L[ℂ] ℂ, ‖S‖ ≤ C ∧ ∀ x, S (L x) = M x := by
  obtain ⟨g, hg⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  have he (y : L.range) : L (g y) = y.val :=
    congrArg Subtype.val (LinearMap.congr_fun hg y)
  have hn (y : L.range) : ‖(M.comp g) y‖ ≤ C * ‖y‖ := by
    change ‖M (g y)‖ ≤ C * ‖y.val‖
    rw [← he y]
    exact hb _
  obtain ⟨S, hs, hS⟩ := exists_extension_norm_eq L.range ((M.comp g).mkContinuous C hn)
  have hSC : ‖S‖ ≤ C := hS.trans_le (ContinuousLinearMap.opNorm_le_bound _ hC hn)
  refine ⟨S, hSC, fun x => (hs (L.rangeRestrict x)).trans ?_⟩
  change M (g (L.rangeRestrict x)) = M x
  have h := hb (g (L.rangeRestrict x) - x)
  rw [map_sub, map_sub, he, show (L.rangeRestrict x).val = L x from rfl, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

variable {Ω : Type} [TopologicalSpace Ω] {A : PlaneAtlas Ω}
variable [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]

def testNorm (b : tests A) := ‖lp A ⟨star b.val, test_star b.property⟩‖

private theorem pairing_bound (β f : tests A) :
    ‖pairing β f‖ ≤ (testNorm β + testNorm (times (Field.proj A) β)) *
      ‖weighted A (diff A plus f)‖ := by
  let Z := times (Field.proj A)
  let B (b : tests A) := ‖lp A ⟨star b.val, test_star b.property⟩‖
  change ‖pairing β f‖ ≤ (B β + B (Z β)) * _
  have hn (g : tests A) : ‖lp A (diff A minus g)‖ = ‖lp A (diff A plus g)‖ := (norm_diff plus g).symm
  have hp : diff A plus (Z f) = Z (diff A plus f) := by
    apply Subtype.ext
    change W A plus (A.proj * f.val) = _
    rw [W_mul _ (Field.proj A) f.property.1, W_plus_proj, zero_mul, zero_add]
    rfl
  have hm : diff A minus (Z f) = (2 : ℂ) • f + Z (diff A minus f) := by
    apply Subtype.ext
    change W A minus (A.proj * f.val) = _
    rw [W_mul _ (Field.proj A) f.property.1, W_minus_proj]
    rfl
  have he : (2 : ℂ) * pairing β f = pairing β (diff A minus (Z f)) - pairing (Z β) (diff A minus f) := by
    rw [hm, map_add, map_smul, show pairing β (Z (diff A minus f)) = _ from pairing_times (Field.proj A) β _]
    exact (add_sub_cancel_right _ _).symm
  have h := (norm_sub_le (pairing β (diff A minus (Z f))) (pairing (Z β) (diff A minus f))).trans
    (add_le_add (pairing_le _ _) (pairing_le _ _))
  rw [← he, norm_mul, hn, hn, hp] at h
  have h₁ := norm_fst_le (weighted A (diff A plus f))
  have h₂ := norm_snd_le (weighted A (diff A plus f))
  have hb : 2 * ‖pairing β f‖ ≤ (B β + B (Z β)) * ‖weighted A (diff A plus f)‖ := by
    rw [add_mul,← show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
      (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)))
  linarith [norm_nonneg (pairing β f)]

theorem Selector.distribution_bound {x : Ω} {b : Ω → ℂ} (hb : Selector A b x) :
    ∃ T : Distribution A, T.constant ≤ testNorm ⟨b, hb.test⟩ +
        (testNorm ⟨_, hb.kernel⟩ + testNorm (times (Field.proj A) ⟨_, hb.kernel⟩)) * (1+‖A.proj x‖) ∧
      ∀ {y : Ω}, A.proj y = A.proj x → ∀ {f : Ω → ℂ}, Selector A f y →
      T.val (RiemannCover.kernel A f y) = (∫ z, b z * RiemannCover.kernel A f y z ∂A.area) + (∫ z, RiemannCover.kernel A b x z * f z ∂A.area) := by
  let a := A.proj x
  let β : tests A := ⟨_, hb.kernel⟩
  let B : tests A := ⟨b, hb.test⟩
  let Z := times (coord_field A a)
  obtain ⟨S, hs, hS⟩ := bounded_solution ((weighted A).comp (diff A plus)) (pairing β)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (pairing_bound β)
  simp only [LinearMap.comp_apply] at hS
  let T₀ := pairing B + S.toLinearMap.comp ((weighted A).comp Z)
  obtain ⟨T, hT⟩ := T₀.exists_extend
  have he (k : tests A) : T k.val = pairing B k + S (weighted A (Z k)) := LinearMap.congr_fun hT k
  have ha : Z β = diff A plus B := Subtype.ext hb.away.cancel
  let b' := ‖lp A ⟨star B.val, test_star B.property⟩‖
  have hs' : b' + ‖S‖ * (1+‖a‖) ≤ b' + (testNorm β + testNorm (times (Field.proj A) β)) * (1+‖a‖) :=
    add_le_add_right (mul_le_mul_of_nonneg_right hs (by positivity)) _
  refine ⟨⟨T, b' + ‖S‖ * (1+‖a‖), by dsimp [b']; positivity, ?_, ?_⟩, hs', ?_⟩
  · intro f hf
    let k : tests A := ⟨f, hf⟩
    have hz : Z (diff A plus k) = diff A plus (Z k) := by
      apply Subtype.ext
      change coord A a * W A plus f = W A plus (coord A a * f)
      rw [W_mul _ (coord_field A a) hf.1, W_coord, zero_mul, zero_add]
    change T (diff A plus k).val = 0
    rw [he, hz, hS, show pairing β (Z k) = pairing (Z β) k from pairing_times _ _ _, ha, add_comm]
    exact pairing_parts plus B k
  · intro f hf K hk hs M R hm hr hM hR
    let k : tests A := ⟨f, hf⟩
    have hn : 0 ≤ A.area.real K := measureReal_nonneg
    have hu := norm_lp_le k hk hs hm hM
    have hv : ‖weighted A (Z k)‖ ≤ R * ((1+‖a‖)*R*M) * (1 + A.area.real K) := by
      refine weighted_le (Z k) hk (fun _ h => hs (right_ne_zero_of_mul h)) (by positivity) hr ?_ hR
      intro z hz
      change ‖(A.proj z-a)*f z‖ ≤ _
      rw [norm_mul]
      refine mul_le_mul ?_ (hM _ hz) (norm_nonneg _) (by positivity)
      calc
        _ ≤ ‖A.proj z‖ + ‖a‖ := norm_sub_le _ _
        _ ≤ (1+‖a‖)*R := by nlinarith [hR z hz, norm_nonneg a]
    have hu' : ‖lp A k‖ ≤ R^2 * (M * (1 + A.area.real K)) :=
      hu.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr))
    change ‖T k.val‖ ≤ _
    rw [he]
    calc
      _ ≤ b' * ‖lp A k‖ + ‖S‖ * ‖weighted A (Z k)‖ :=
        (norm_add_le _ _).trans (add_le_add (pairing_le _ _) (S.le_opNorm _))
      _ ≤ b' * (R^2 * (M * (1 + A.area.real K))) + ‖S‖ * (R * ((1+‖a‖)*R*M) * (1 + A.area.real K)) :=
        add_le_add (mul_le_mul_of_nonneg_left hu' (norm_nonneg _)) (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
      _ = _ := by ring
  intro y hy f hf
  let k : tests A := ⟨_, hf.kernel⟩
  let j : tests A := ⟨f, hf.test⟩
  have hx : Z k = diff A plus j := by
    apply Subtype.ext
    change coord A (A.proj x) * RiemannCover.kernel A f y = W A plus f
    rw [← hy]
    exact hf.away.cancel
  change T k.val = _
  rw [he, hx, hS, pairing_eq, pairing_eq]

theorem Selector.interpolates {x : Ω} {b : Ω → ℂ} (h : Selector A b x) (T : Distribution A)
    (hT : ∀ {y : Ω}, A.proj y = A.proj x → ∀ {f : Ω → ℂ}, Selector A f y →
      T.val (RiemannCover.kernel A f y) = (∫ z, b z * RiemannCover.kernel A f y z ∂A.area) + (∫ z, RiemannCover.kernel A b x z * f z ∂A.area)) :
    T.value x ≠ 0 ∧ ∀ y, A.proj y = A.proj x → y ≠ x → T.value y = 0 := by
  have he (y : Ω) (hy : A.proj y = A.proj x) (c : ℂ) (he : b =ᶠ[𝓝 y] fun _ => c) :
      ∃ D : Spot A y, T.value y = c * ∫ z, D.test z ∂A.area := by
    have ha : y ∉ tsupport (RiemannCover.kernel A b x) :=
      fun hh => h.away ⟨y, support_divide _ _ _ hh, hy⟩
    have hzero := notMem_tsupport_iff_eventuallyEq.mp ha
    obtain ⟨D, hD⟩ := Spot.exists_small (A := A) (he.and hzero)
    have h₁ (z : Ω) : b z * D.test z = c * D.test z := by
      by_cases hz : z ∈ D.set
      · exact congrArg (· * D.test z) (hD hz).1
      rw [D.test_zero (.inl hz), mul_zero, mul_zero]
    have h₂ (z : Ω) : RiemannCover.kernel A b x z * D.bump z = 0 := by
      by_cases hz : z ∈ D.set
      · exact mul_eq_zero_of_left (hD hz).2 _
      exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun ht => hz (D.supported ht)))
    refine ⟨D, ?_⟩
    rw [T.value_eq D.selector, hT hy D.selector]
    change (∫ z, b z * D.test z ∂A.area) + (∫ z, RiemannCover.kernel A b x z * D.bump z ∂A.area) = _
    simp only [h₁, h₂, integral_zero, add_zero, integral_const_mul]
  refine ⟨?_, fun y hy hn => ?_⟩
  · obtain ⟨D, hD⟩ := he x rfl 1 h.one
    rw [hD, one_mul]
    exact D.integral_test_ne
  obtain ⟨D, hD⟩ := he y hy 0 (h.other y hy hn)
  rw [hD, zero_mul]

theorem Distribution.estimate_bound (T : Distribution A) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, |deriv cut t| ≤ M) (x : Ω) (D : Spot A x) (hD : D.radius ≤ 1) :
    ‖T.value x‖ * D.radius^2 ≤ (T.constant * (1+Real.pi) * 2 * M) * (1+‖A.proj x‖)^2 := by
  have ht := T.nonneg
  have hR : 1 ≤ 1+‖A.proj x‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hz (y : Ω) (hy : y ∈ D.set) : ‖A.proj y‖ ≤ 1+‖A.proj x‖ := by
    linarith [D.dist_le hy, norm_sub_norm_le (A.proj y) (A.proj x)]
  have h := T.bound D.test_mem D.compact (subset_closure.trans D.supported_test)
    (show 0 ≤ 2 * (D.radius^2)⁻¹ * M by positivity) hR (fun y _ => D.test_bound hM hm y) hz
  have ha : A.area.real D.set ≤ Real.pi := by
    rw [D.area]
    exact mul_le_of_le_one_left Real.pi_pos.le (pow_le_one₀ D.pos.le hD)
  rw [T.value_eq D.selector]
  calc
    _ ≤ (T.constant * (1+‖A.proj x‖)^2 * (1+A.area.real D.set) * (2 * (D.radius^2)⁻¹ * M)) * D.radius^2 :=
      mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = T.constant * (1+A.area.real D.set) * 2 * M * (1+‖A.proj x‖)^2 := by
      have := D.pos.ne'
      field_simp
    _ ≤ _ := by gcongr

end
end ZilberPink.RiemannCover

/-!
## Interpolation in sheets over disks of fixed radius
-/

namespace ZilberPink.RiemannCover
open Function Set Filter MeasureTheory Energy Metric
open scoped Topology ContDiff
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω]
variable {A : PlaneAtlas Ω} {x : Ω} (D : Spot A x)

private def density (r : ℝ) (w : ℂ) : ℂ :=
  if w = 0 then 0 else radial 0 r w * ↑(2 * (r^2)⁻¹ * deriv cut (argument 0 r w))

def diskValue (r : ℝ) : ℂ := (∫ w, density r w) + (∫ w, density r w)

private theorem Spot.integral_density :
    (∫ y, D.bump y * D.test y ∂A.area) = ∫ w, density D.radius w := by
  let B : Disk := ⟨A.proj x, D.radius, D.pos⟩
  have h : A.SectionOn B D.chart.lift := ⟨D.chart.cont, fun z hz => D.chart.proj z (D.incl hz)⟩
  have h₁ (y : Ω) (hy : y ∉ D.chart.lift '' B.region) : D.bump y * D.test y = 0 := by
    rw [D.test_zero (.inl hy), mul_zero]
  have h₂ (w : ℂ) (hw : w ∉ B.region) : density D.radius (w - A.proj x) = 0 := by
    change w ∉ closedBall (A.proj x) D.radius at hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have hm : D.radius < ‖w - A.proj x‖ := lt_of_not_ge hw
    have hc : 1 ≤ argument 0 D.radius (w - A.proj x) := by
      rw [argument, sub_zero,← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos D.pos), one_mul]
      exact pow_le_pow_left₀ D.pos.le hm.le 2
    simp [density, radial, cut_zero hc]
  have hc : Continuous (fun y => D.bump y * D.test y) :=
    D.selector.test.1.continuous.mul D.test_mem.1.continuous
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h₁,← h.map_area A.euclidean_area,
    integral_map D.chart.cont.measurable.aemeasurable hc.aestronglyMeasurable]
  calc
    _ = ∫ w in B.region, density D.radius (w - A.proj x) := by
      apply setIntegral_congr_fun B.measurable
      intro w hw
      let y := D.chart.lift w
      have hy : y ∈ D.chart.region := D.chart.mem (D.incl hw)
      have he : A.proj y = w := D.chart.proj w (D.incl hw)
      change D.bump y * D.test y = _
      by_cases hn : w = A.proj x
      · simp [D.test_zero (.inr (he.trans hn)), density, hn]
      rw [D.test_eq hy (by rwa [he]), Spot.bump, indicator_of_mem hy, comp_apply, he]
      simp [density, sub_ne_zero.mpr hn, radial, argument]
    _ = ∫ w, density D.radius (w - A.proj x) := setIntegral_eq_integral_of_forall_compl_eq_zero h₂
    _ = _ := by simp only [sub_eq_add_neg, integral_add_right_eq_self]

private theorem Spot.testNorm_le (b : tests A) {B : ℝ} (hB : 0 ≤ B)
    (hs : support b.val ⊆ D.set) (hb : ∀ y ∈ D.set, ‖b.val y‖ ≤ B) :
    testNorm b ≤ B * (1 + D.radius^2 * Real.pi) := by
  rw [← D.area]
  apply norm_lp_le _ D.compact _ hB
  · intro y hy
    change ‖star (b.val y)‖ ≤ B
    rw [norm_star]
    exact hb y hy
  · intro y hy
    exact hs (fun hz => hy (by change star (b.val y) = 0; rw [hz, star_zero]))

def diskCost (r R M : ℝ) : ℝ :=
  let K := 1 + r^2 * Real.pi
  let B := 2 * (r^2)⁻¹ * M
  K + (B * K + (R+r) * B * K) * (1+R)

theorem Spot.interpolator {R M : ℝ} (hR : ‖A.proj x‖ ≤ R)
    (hM : 0 ≤ M) (hm : ∀ u ∈ Icc (0 : ℝ) 1, |deriv cut u| ≤ M) :
    ∃ T : Distribution A, T.constant ≤ diskCost D.radius R M ∧
      T.value x = diskValue D.radius ∧ T.value x ≠ 0 ∧
      ∀ y, A.proj y = A.proj x → y ≠ x → T.value y = 0 := by
  obtain ⟨T, hc, he⟩ := D.selector.distribution_bound
  refine ⟨T, ?_, ?_, D.selector.interpolates T he⟩
  · have hR' := (norm_nonneg _).trans hR
    have hr := D.pos
    let B := 2 * (D.radius^2)⁻¹ * M
    let K := 1 + D.radius^2 * Real.pi
    have hB : 0 ≤ B := by unfold B; positivity
    have hK : 0 ≤ K := by unfold K; positivity
    let b : tests A := ⟨D.bump, D.selector.test⟩
    let e : tests A := ⟨D.test, D.test_mem⟩
    have hb : testNorm b ≤ 1*K := by
      refine D.testNorm_le b zero_le_one (subset_closure.trans D.supported) fun y hy => ?_
      change ‖D.bump y‖ ≤ 1
      rw [Spot.bump, indicator_of_mem (D.region hy), comp_apply, radial, Complex.norm_real, Real.norm_eq_abs,
        cut, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    have hs : support e.val ⊆ D.set := subset_closure.trans D.supported_test
    have hu : testNorm e ≤ B*K := D.testNorm_le e hB hs fun y _ => D.test_bound hM hm y
    have hv : testNorm (times (Field.proj A) e) ≤ (R + D.radius)*B*K := by
      refine D.testNorm_le _ (by positivity) (fun _ h => hs (right_ne_zero_of_mul h)) fun y hy => ?_
      change ‖A.proj y * D.test y‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (by linarith [D.dist_le hy, norm_sub_norm_le (A.proj y) (A.proj x)])
        (D.test_bound hM hm y) (norm_nonneg _) (by positivity)
    rw [one_mul] at hb
    exact hc.trans (add_le_add hb (mul_le_mul (add_le_add hu hv)
      (add_le_add_right hR 1) (by positivity) (by positivity)))
  · rw [T.value_eq D.selector, he rfl D.selector]
    change (∫ y, D.bump y * D.test y ∂A.area) + (∫ y, D.test y * D.bump y ∂A.area) = _
    simp only [mul_comm (D.test _) (D.bump _), D.integral_density, diskValue]

end
end ZilberPink.RiemannCover

/-!
## A uniform growth bound for interpolation, independent of the covering
-/

namespace ZilberPink.RiemannCover
open Function Set Filter MeasureTheory Energy PathCover
open scoped Topology ContDiff
noncomputable section

/-- A single growth constant works on all coverings when the number and size of the
punctures and the mark are bounded and the mark's disk radius is bounded below. -/
theorem separator_uniform (n : ℕ) (R r : ℝ) (hR : 1 ≤ R) (hr : 0 < r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type} [TopologicalSpace Ω] [T2Space Ω] {P : Finset ℂ}
      {π : Ω → punctured P} (hc : IsCoveringMap π) (x : Ω),
      P.card ≤ n → size P ≤ R → ‖(π x).val‖ ≤ R → r ≤ radius P (π x).val →
      ∃ f : Ω → ℂ,
        (∀ y, AnalyticAt ℂ (f ∘ ((PlaneAtlas.ofCovering (isOpen_punctured P) hc).chart y).lift) (π y).val) ∧
        (∀ y, ‖f y‖ ≤ B * (1 + ‖(π y).val‖)^(2 + n * 2)) ∧
        f x = 1 ∧ ∀ y, π y = π x → y ≠ x → f y = 0 := by
  obtain ⟨M, hM, hm⟩ := cut_bound
  let C := diskCost r R M * (1+Real.pi) * 2 * M
  have hC : 0 ≤ C := by unfold C diskCost; positivity
  let K := C * (4 * R^n)^2
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K / (‖diskValue r‖ * r^2), by positivity, ?_⟩
  intro Ω _ _ P π hc x hn hP hx hrad
  borelize Ω
  let A := PlaneAtlas.ofCovering (isOpen_punctured P) hc
  obtain ⟨D, hD⟩ := exists_spot hc x
  let E : Spot A x := ⟨D.chart, D.mem, r, hr,(Metric.closedBall_subset_closedBall (hrad.trans_eq hD.symm)).trans D.incl⟩
  obtain ⟨T, hc', hd, hT, h₀⟩ := E.interpolator hx hM hm
  change T.value x = diskValue r at hd
  have he (y : Ω) (D' : Spot A y) (hD' : D'.radius ≤ 1) :
      ‖T.value y‖ * D'.radius^2 ≤ C * (1+‖A.proj y‖)^2 := by
    refine (T.estimate_bound hM hm y D' hD').trans ?_
    unfold C
    gcongr
  have hs := one_le_size P
  have hz : r ≤ ‖zeros P (A.proj x)‖ := by
    refine hrad.trans (div_le_self (norm_nonneg _) ?_)
    have h : 1 ≤ (size P * (1 + ‖(π x).val‖))^P.card :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le hs (le_add_of_nonneg_right (norm_nonneg _)))
    linarith
  let g : Ω → ℂ := fun y => T.value y * (zeros P (A.proj y))^2
  have hg : g x ≠ 0 := mul_ne_zero hT (pow_ne_zero _ (zeros_ne (π x).property))
  let C' := C * (4 * (size P)^P.card)^2
  have hb (y : Ω) : ‖g y‖ ≤ C' * (1 + ‖A.proj y‖)^(2 + P.card * 2) := by
    obtain ⟨D, hD⟩ := exists_spot hc y
    have hr := he y D (hD.trans_le (radius_incl (π y).property).1)
    let R := 1 + ‖A.proj y‖
    let B := 4 * (size P * R)^P.card
    have hs := one_le_size P
    have hn : 0 < B := by unfold B R; positivity
    rw [hD] at hr
    change ‖T.value y‖ * (‖zeros P (A.proj y)‖ / B)^2 ≤ C * R^2 at hr
    rw [div_pow,← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hn)] at hr
    change ‖T.value y * (zeros P (A.proj y))^2‖ ≤ C' * R^(2 + P.card*2)
    rw [norm_mul, norm_pow]
    refine hr.trans_eq ?_
    unfold B C'
    rw [mul_pow (size P), pow_add, pow_mul]
    ring
  have hlow : 0 < ‖diskValue r‖ * r^2 := by rw [←hd]; positivity
  have hden : ‖diskValue r‖ * r^2 ≤ ‖g x‖ := by
    rw [←hd, show g x = _ from rfl, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hz 2) (norm_nonneg _)
  have hC' : C' ≤ K := by
    have h : size P ^ P.card ≤ R^n :=
      (pow_le_pow_left₀ (zero_le_one.trans hs) hP _).trans (pow_le_pow_right₀ hR hn)
    unfold C' K
    gcongr
  refine ⟨fun y => g y / g x, ?_, ?_, div_self hg, ?_⟩
  · intro y
    have hz : AnalyticAt ℂ (A.proj ∘ (A.chart y).lift) (A.proj y) :=
      analyticAt_id.congr (proj_germ A y).symm
    have ha := (analytic_zeros P _).comp hz
    exact ((T.analytic y).mul (ha.pow 2)).div_const
  · intro y
    change ‖g y / g x‖ ≤ K / (‖diskValue r‖ * r^2) * (1 + ‖A.proj y‖)^(2 + n * 2)
    rw [norm_div, div_mul_eq_mul_div]
    apply div_le_div₀ (by positivity) _ hlow hden
    exact (hb y).trans (mul_le_mul hC' (pow_le_pow_right₀
      (le_add_of_nonneg_right (norm_nonneg _)) (by omega)) (by positivity) hK)
  intro y hy hn
  have h : T.value y = 0 := h₀ y (congrArg Subtype.val hy) hn
  simp [g, h]

end
end ZilberPink.RiemannCover
