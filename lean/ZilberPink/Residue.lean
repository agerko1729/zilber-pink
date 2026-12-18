import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.Ultrafilter.Defs
import ZilberPink.Comparison

/-!
# Moderate and negligible complex sequences at a fixed threshold

The scale tends to infinity along a specified filter. For a fixed
nonnegative real threshold, the moderate growth bound applies at
every larger exponent. Negligible decay requires some larger
exponent. A gap between two exponents absorbs constant factors
and sums of powers. Moderate sequences thus form a ring, with
the negligible sequences as an ideal. On an ultrafilter every
non-negligible sequence is eventually nonzero with moderate inverse.
-/

namespace ZilberPink

open Filter
open scoped Topology

/-- Integer power tests are equivalent to all positive real
exponents in the growth bound. -/
theorem subpower_iff_rpow {l : Filter ℕ} {b u : ℕ → ℕ} (hu : Tendsto u l atTop) :
    Subpower l b u ↔ ∀ r : ℝ, 0 < r → ∀ᶠ n in l, (b n : ℝ) ≤ (u n : ℝ) ^ r := by
  constructor
  · intro h r hr
    obtain ⟨k, hk⟩ := exists_nat_gt r⁻¹
    have hk0 : k ≠ 0 := by exact_mod_cast ((inv_pos.mpr hr).trans hk).ne'
    have hi : (k : ℝ)⁻¹ ≤ r := by simpa using inv_anti₀ (inv_pos.mpr hr) hk.le
    filter_upwards [h k, hu.eventually (eventually_ge_atTop 1)] with n hn h1
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1) hi)
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hk0).mp
    rw [Real.rpow_inv_natCast_pow (by positivity) hk0]
    exact_mod_cast hn
  · intro h k
    by_cases hk : k = 0
    · simpa [hk] using hu.eventually (eventually_ge_atTop 1)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    filter_upwards [h (k : ℝ)⁻¹ (inv_pos.mpr hk0)] with n hn
    have hp := pow_le_pow_left₀ (by positivity) hn k
    rw [Real.rpow_inv_natCast_pow (by positivity) hk] at hp
    exact_mod_cast hp

namespace Precision

/-- Growth bounded at every exponent strictly above the threshold. -/
def Moderate (l : Filter ℕ) (u : ℕ → ℕ) (g : ℝ) (x : ℕ → ℂ) : Prop :=
  ∀ r : ℝ, g < r → ∀ᶠ n in l, ‖x n‖ ≤ Real.exp ((u n : ℝ) ^ r)

/-- Decay at some exponent strictly above the threshold. -/
def Negligible (l : Filter ℕ) (u : ℕ → ℕ) (g : ℝ) (x : ℕ → ℂ) : Prop :=
  ∃ r : ℝ, g < r ∧ ∀ᶠ n in l, ‖x n‖ ≤ Real.exp (-((u n : ℝ) ^ r))

variable {l : Filter ℕ} {u : ℕ → ℕ} {g : ℝ} {x y : ℕ → ℂ}

theorem Moderate.of_norm_le (hy : Moderate l u g y) (h : ∀ᶠ n in l, ‖x n‖ ≤ ‖y n‖) :
    Moderate l u g x :=
  fun r hr => (h.and (hy r hr)).mono (fun _ hn => hn.1.trans hn.2)

theorem Negligible.of_norm_le (hy : Negligible l u g y) (h : ∀ᶠ n in l, ‖x n‖ ≤ ‖y n‖) :
    Negligible l u g x := by
  obtain ⟨r, hr, hbound⟩ := hy
  exact ⟨r, hr, (h.and hbound).mono (fun _ hn => hn.1.trans hn.2)⟩

theorem Moderate.congr (hx : Moderate l u g x) (he : x =ᶠ[l] y) : Moderate l u g y :=
  hx.of_norm_le (he.mono (fun _ hn => (congrArg norm hn).ge))

theorem Negligible.congr (hx : Negligible l u g x) (he : x =ᶠ[l] y) : Negligible l u g y :=
  hx.of_norm_le (he.mono (fun _ hn => (congrArg norm hn).ge))

theorem Negligible.moderate (hx : Negligible l u g x) : Moderate l u g x := by
  obtain ⟨s, _, hs⟩ := hx
  intro r _
  filter_upwards [hs] with n hn
  apply hn.trans
  exact Real.exp_le_exp.mpr ((neg_nonpos.mpr (by positivity)).trans (by positivity))

theorem negligible_zero (l : Filter ℕ) (u : ℕ → ℕ) (g : ℝ) : Negligible l u g (fun _ => 0) :=
  ⟨g + 1, lt_add_one _, Eventually.of_forall (fun _ => by rw [norm_zero]; exact (Real.exp_pos _).le)⟩

theorem moderate_zero (l : Filter ℕ) (u : ℕ → ℕ) (g : ℝ) : Moderate l u g (fun _ => 0) :=
  (negligible_zero l u g).moderate

theorem moderate_one (l : Filter ℕ) (u : ℕ → ℕ) (g : ℝ) : Moderate l u g (fun _ => 1) := by
  intro r _
  exact Eventually.of_forall (fun n => by rw [norm_one, Real.one_le_exp_iff]; positivity)

theorem Moderate.neg (hx : Moderate l u g x) : Moderate l u g (fun n => -x n) := by
  simpa only [Moderate, norm_neg] using hx

theorem Negligible.neg (hx : Negligible l u g x) : Negligible l u g (fun n => -x n) := by
  simpa only [Negligible, norm_neg] using hx

private theorem double_exp {a b : ℝ} (h : 1 + a ≤ b) : Real.exp a + Real.exp a ≤ Real.exp b := by
  apply le_trans _ (Real.exp_le_exp.mpr h)
  rw [Real.exp_add, ← two_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le

section Growth

variable (hu : 0 ≤ g ∧ Tendsto u l atTop)

include hu

private theorem power_tendsto {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => (u n : ℝ) ^ r) l atTop :=
  (tendsto_rpow_atTop hr).comp (tendsto_natCast_atTop_atTop.comp hu.2)

private theorem double_power {r s : ℝ} (hrs : r < s) :
    ∀ᶠ n in l, (u n : ℝ) ^ r + (u n : ℝ) ^ r ≤ (u n : ℝ) ^ s := by
  filter_upwards [hu.2.eventually (eventually_gt_atTop 0),
    (power_tendsto hu (sub_pos.mpr hrs)).eventually (eventually_ge_atTop 2)] with n hn hpow
  have hb : 0 < (u n : ℝ) := by exact_mod_cast hn
  calc
    _ = 2 * (u n : ℝ) ^ r := (two_mul _).symm
    _ ≤ (u n : ℝ) ^ (s - r) * (u n : ℝ) ^ r :=
      mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hb.le _)
    _ = (u n : ℝ) ^ s := by rw [← Real.rpow_add hb, sub_add_cancel]

private theorem one_add_power {r s : ℝ} (hr : g < r) (hrs : r < s) :
    ∀ᶠ n in l, 1 + (u n : ℝ) ^ r ≤ (u n : ℝ) ^ s := by
  filter_upwards [(power_tendsto hu (hu.1.trans_lt hr)).eventually (eventually_ge_atTop 1),
    double_power hu hrs] with n hn hb
  exact (add_le_add hn le_rfl).trans hb

theorem moderate_const (c : ℂ) : Moderate l u g (fun _ => c) := by
  intro r hr
  exact (Real.tendsto_exp_atTop.comp (power_tendsto hu (hu.1.trans_lt hr))).eventually
    (eventually_ge_atTop ‖c‖)

theorem Moderate.add (hx : Moderate l u g x) (hy : Moderate l u g y) :
    Moderate l u g (fun n => x n + y n) := by
  intro s hs
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  filter_upwards [hx r hr, hy r hr, one_add_power hu hr hrs] with n hxn hyn hb
  exact (norm_add_le _ _).trans ((add_le_add hxn hyn).trans (double_exp hb))

theorem Moderate.sub (hx : Moderate l u g x) (hy : Moderate l u g y) :
    Moderate l u g (fun n => x n - y n) := by
  simpa only [sub_eq_add_neg] using hx.add hu hy.neg

theorem Moderate.mul (hx : Moderate l u g x) (hy : Moderate l u g y) :
    Moderate l u g (fun n => x n * y n) := by
  intro s hs
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  filter_upwards [hx r hr, hy r hr, double_power hu hrs] with n hxn hyn hb
  rw [norm_mul]
  apply (mul_le_mul hxn hyn (norm_nonneg _) (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp]
  exact hb

theorem Negligible.add (hx : Negligible l u g x) (hy : Negligible l u g y) :
    Negligible l u g (fun n => x n + y n) := by
  obtain ⟨s, hs, hxs⟩ := hx
  obtain ⟨t, ht, hyt⟩ := hy
  obtain ⟨r, hr, hrst⟩ := exists_between (lt_min hs ht)
  refine ⟨r, hr, ?_⟩
  filter_upwards [hxs, hyt, one_add_power hu hr hrst, hu.2.eventually (eventually_ge_atTop 1)]
    with n hxn hyn hb hn
  have hn' : 1 ≤ (u n : ℝ) := by exact_mod_cast hn
  have he (a : ℝ) (ha : min s t ≤ a) :
      Real.exp (-((u n : ℝ) ^ a)) ≤ Real.exp (-((u n : ℝ) ^ min s t)) :=
    Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow_of_exponent_le hn' ha))
  apply (norm_add_le _ _).trans
  apply (add_le_add (hxn.trans (he s (min_le_left _ _))) (hyn.trans (he t (min_le_right _ _)))).trans
  exact double_exp (by linarith)

theorem Negligible.sub (hx : Negligible l u g x) (hy : Negligible l u g y) :
    Negligible l u g (fun n => x n - y n) := by
  simpa only [sub_eq_add_neg] using hx.add hu hy.neg

theorem Moderate.mul_negligible (hx : Moderate l u g x) (hy : Negligible l u g y) :
    Negligible l u g (fun n => x n * y n) := by
  obtain ⟨s, hs, hys⟩ := hy
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  refine ⟨r, hr, ?_⟩
  filter_upwards [hx r hr, hys, double_power hu hrs] with n hxn hyn hb
  rw [norm_mul]
  apply (mul_le_mul hxn hyn (norm_nonneg _) (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

theorem Negligible.mul_moderate (hx : Negligible l u g x) (hy : Moderate l u g y) :
    Negligible l u g (fun n => x n * y n) := by
  simpa only [mul_comm] using hy.mul_negligible hu hx

theorem Negligible.mul (hx : Negligible l u g x) (hy : Negligible l u g y) :
    Negligible l u g (fun n => x n * y n) :=
  hx.moderate.mul_negligible hu hy

/-- Negligibility of a fixed power implies negligibility of the
sequence itself. -/
theorem Negligible.of_pow {k : ℕ} (hx : Negligible l u g (fun n => x n ^ k)) :
    Negligible l u g x := by
  obtain ⟨s, hs, hxs⟩ := hx
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  refine ⟨r, hr, ?_⟩
  filter_upwards [hxs, hu.2.eventually (eventually_gt_atTop 0),
    (power_tendsto hu (sub_pos.mpr hrs)).eventually (eventually_gt_atTop (k : ℝ))] with n hn hu' hk
  have hp : 0 < (u n : ℝ) := by exact_mod_cast hu'
  have hl : (k : ℝ) * (u n : ℝ) ^ r < (u n : ℝ) ^ s := by
    calc
      _ < (u n : ℝ) ^ (s - r) * (u n : ℝ) ^ r :=
        mul_lt_mul_of_pos_right hk (Real.rpow_pos_of_pos hp _)
      _ = (u n : ℝ) ^ s := by rw [← Real.rpow_add hp, sub_add_cancel]
  rw [norm_pow] at hn
  apply le_of_lt
  apply lt_of_pow_lt_pow_left₀ k (Real.exp_pos _).le
  apply hn.trans_lt
  rw [← Real.exp_nat_mul, Real.exp_lt_exp, mul_neg]
  exact neg_lt_neg hl

variable {I : Type*} {f : I → ℕ → ℂ}

theorem Moderate.sum (s : Finset I) (hf : ∀ i ∈ s, Moderate l u g (f i)) :
    Moderate l u g (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using moderate_zero l u g
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self ..)).add hu (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem Negligible.sum (s : Finset I) (hf : ∀ i ∈ s, Negligible l u g (f i)) :
    Negligible l u g (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using negligible_zero l u g
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self ..)).add hu (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem Moderate.prod (s : Finset I) (hf : ∀ i ∈ s, Moderate l u g (f i)) :
    Moderate l u g (fun n => ∏ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using moderate_one l u g
  | @insert a s ha ih =>
    simpa only [Finset.prod_insert ha] using
      (hf a (Finset.mem_insert_self ..)).mul hu (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- The index of a selected sequence may vary along the filter.
A finite family of negligible sequences still gives negligible selections. -/
theorem Negligible.select [Finite I] (hf : ∀ i, Negligible l u g (f i)) (idx : ℕ → I) :
    Negligible l u g (fun n => f (idx n) n) := by
  classical
  letI := Fintype.ofFinite I
  have hi (i : I) : Negligible l u g (fun n => if i = idx n then f i n else 0) := by
    apply (hf i).of_norm_le
    exact Eventually.of_forall (fun _ => by split <;> simp)
  simpa using Negligible.sum hu Finset.univ (fun i _ => hi i)

theorem Negligible.tendsto_zero (hx : Negligible l u g x) : Tendsto x l (𝓝 0) := by
  obtain ⟨r, hr, hxr⟩ := hx
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp (power_tendsto hu (hu.1.trans_lt hr))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hxr, ht.eventually (gt_mem_nhds hε)] with n hn he
  rw [dist_zero_right]
  exact hn.trans_lt he

end Growth

/-- On an ultrafilter, failure of the decay bound gives a moderate
reciprocal and excludes zeros eventually. -/
theorem inv_of_not_negligible {L : Ultrafilter ℕ} (hx : ¬ Negligible L u g x) :
    (∀ᶠ n in (L : Filter ℕ), x n ≠ 0) ∧ Moderate L u g (fun n => (x n)⁻¹) := by
  have hb (r : ℝ) (hr : g < r) : ∀ᶠ n in (L : Filter ℕ), Real.exp (-((u n : ℝ) ^ r)) < ‖x n‖ := by
    have hn : ¬ ∀ᶠ n in (L : Filter ℕ), ‖x n‖ ≤ Real.exp (-((u n : ℝ) ^ r)) :=
      fun h => hx ⟨r, hr, h⟩
    exact (Ultrafilter.eventually_not.mpr hn).mono (fun _ h => lt_of_not_ge h)
  constructor
  · filter_upwards [hb (g + 1) (lt_add_one _)] with n hn
    exact norm_pos_iff.mp ((Real.exp_pos _).trans hn)
  · intro r hr
    filter_upwards [hb r hr] with n hn
    rw [norm_inv, ← inv_inv (Real.exp _), ← Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hn.le

theorem not_negligible_iff_inv {L : Ultrafilter ℕ} (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) :
    ¬ Negligible L u g x ↔
      (∀ᶠ n in (L : Filter ℕ), x n ≠ 0) ∧ Moderate L u g (fun n => (x n)⁻¹) := by
  refine ⟨inv_of_not_negligible, ?_⟩
  rintro ⟨hn, hm⟩ hx
  have he : Negligible L u g (fun _ => 1) :=
    (hx.mul_moderate hu hm).congr (hn.mono (fun _ h => mul_inv_cancel₀ h))
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (he.tendsto_zero hu))

end Precision
end ZilberPink
