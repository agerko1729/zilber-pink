import ZilberPink.Spectrum.Local.Places
import ZilberPink.Spectrum.Lifting.Rounding
import Mathlib.NumberTheory.NumberField.ClassNumber
import ZilberPink.Spectrum.Local.Product
import ZilberPink.Spectrum.Local.Minor

/-!
# Balancing the places by a common scalar

For §A3 of OpenAI's *Adelic comparison for tensors and Hodge
filtrations*, only bounded approximation in the product-formula
hyperplane is needed. Start with Dirichlet's unit lattice, then adjoin
one finite place at a time using a generator of a principal prime power.
-/

namespace ZilberPink.Spectrum.Scaled
open NumberField
open scoped nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K]

private theorem finite_one (v : FinitePlace K) {x : 𝓞 K} (hx : x ∉ v.maximalIdeal.asIdeal) :
    finiteAbs v (x:K) = 1 := by
  have hv := (FinitePlace.norm_eq_one_iff_notMem K v.maximalIdeal x).mpr hx
  rw [FinitePlace.norm_embedding_eq] at hv
  change v (algebraMap (𝓞 K) K x) ^ (Scaling.factor v)⁻¹ = 1
  rw [hv, Real.one_rpow]

/-- A prime power generator changes exactly one finite absolute value. -/
private theorem prime_scalar (v : FinitePlace K) :
    ∃ x : K, x ≠ 0 ∧ finiteAbs v x < 1 ∧ ∀ w : FinitePlace K, w ≠ v → finiteAbs w x = 1 := by
  let P := v.maximalIdeal.asIdeal
  let I : (Ideal (𝓞 K))⁰ := ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr v.maximalIdeal.ne_bot⟩
  let m := classNumber K
  have hp : Submodule.IsPrincipal (P^m) := by
    apply (ClassGroup.mk0_eq_one_iff (I^m).property).mp
    change ClassGroup.mk0 (I^m) = 1
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨x, hx⟩ := hp.principal
  change P^m = Ideal.span {x} at hx
  have hn : x ≠ 0 := fun he => pow_ne_zero m v.maximalIdeal.ne_bot
    (hx.trans (Ideal.span_singleton_eq_bot.mpr he))
  refine ⟨x, by simpa using hn, ?_, fun w hw => finite_one w fun he => ?_⟩
  · have hv : x ∈ P := (Ideal.span_singleton_le_iff_mem _).mp (hx ▸ Ideal.pow_le_self (classNumber_ne_zero K))
    have hl := (FinitePlace.norm_lt_one_iff_mem K v.maximalIdeal x).mpr hv
    rw [FinitePlace.norm_embedding_eq] at hl
    exact Real.rpow_lt_one (v.val.nonneg _) hl (inv_pos.mpr (Scaling.pos v))
  have hw' : P^m ≤ w.maximalIdeal.asIdeal := hx.le.trans ((Ideal.span_singleton_le_iff_mem _).mpr he)
  have hle := (Ideal.IsPrime.pow_le_iff (classNumber_ne_zero K)).mp hw'
  have heq := v.maximalIdeal.isMaximal.eq_of_le w.maximalIdeal.isPrime.ne_top hle
  exact hw (FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective heq.symm))

theorem log_product_eq_zero (s : Finset (Places K)) {x : K} (hx : x ≠ 0)
    (hu : ∀ v ∉ s, placesAbs v x = 1) :
    ∑ v ∈ s, weight v * Real.log (placesAbs v x) = 0 := by
  have h₁ := log_product_nonneg s hx (fun v hv => (hu v hv).le)
  have h₂ := log_product_nonneg s (inv_ne_zero hx) (fun v hv => by rw [map_inv₀, hu v hv, inv_one])
  simp only [map_inv₀, Real.log_inv, mul_neg, Finset.sum_neg_distrib, neg_nonneg] at h₂
  exact le_antisymm h₂ h₁

private def Approximates (s : Finset (Places K)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Places K → ℝ, (∑ v ∈ s, weight v * a v) = 0 →
    ∃ x : K, x ≠ 0 ∧ (∀ v ∉ s, placesAbs v x = 1) ∧ ∀ v ∈ s, |Real.log (placesAbs v x) - a v| ≤ C

private theorem units_approx : Approximates (atInfinity K) := by
  obtain ⟨C, hC⟩ := LatticeLift.unit_approx K
  refine ⟨max C 0, le_max_right _ _, fun a ha => ?_⟩
  rw [atInfinity, Finset.sum_disjSum, Finset.sum_empty, add_zero] at ha
  change (∑ v : InfinitePlace K, (v.mult:ℝ) / Module.finrank ℚ K * a (.inl v)) = 0 at ha
  simp only [div_mul_eq_mul_div, ← Finset.sum_div] at ha
  have he := (div_eq_zero_iff.mp ha).resolve_right (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
  obtain ⟨u, hu⟩ := hC _ he
  refine ⟨u, by simp, ?_, ?_⟩
  · rintro (v | v) hv
    · exact (hv (inl_mem_atInfinity v)).elim
    exact finite_one v (v.maximalIdeal.asIdeal.notMem_of_isUnit u.isUnit)
  rintro (v | v) hv
  · exact (hu v).trans (le_max_left _ _)
  exact (inr_not_mem_atInfinity v hv).elim

open Classical in
private theorem add_place {s : Finset (Places K)} (hs : atInfinity K ⊆ s)
    (h : Approximates s) (w : Places K) : Approximates (insert w s) := by
  by_cases hw : w ∈ s
  · rwa [Finset.insert_eq_of_mem hw]
  obtain ⟨x, hx, hl, he⟩ : ∃ x : K, x ≠ 0 ∧ placesAbs w x < 1 ∧
      ∀ v ∉ insert w s, placesAbs v x = 1 := by
    rcases w with w | w
    · exact (hw (hs (inl_mem_atInfinity w))).elim
    obtain ⟨x, hx, hl, he⟩ := prime_scalar w
    refine ⟨x, hx, hl, ?_⟩
    rintro (v | v) hv
    · exact (hv (Finset.mem_insert_of_mem (hs (inl_mem_atInfinity v)))).elim
    exact he v fun h => hv (h ▸ Finset.mem_insert_self _ _)
  let l v := Real.log (placesAbs v x)
  have hl' : l w ≠ 0 := (Real.log_neg ((placesAbs w).pos hx) hl).ne
  have hsum : ∑ v ∈ insert w s, weight v * l v = 0 := log_product_eq_zero _ hx he
  obtain ⟨C, hc, hC⟩ := h
  let D := ∑ v ∈ insert w s, |l v|
  refine ⟨C + D, add_nonneg hc (Finset.sum_nonneg fun _ _ => abs_nonneg _), fun a ha => ?_⟩
  let t := a w / l w
  let b v := a v - t * l v
  have hb : b w = 0 := by simp only [b, t, div_mul_cancel₀ _ hl', sub_self]
  have hb' : ∑ v ∈ s, weight v * b v = 0 := by
    have hi : ∑ v ∈ insert w s, weight v * b v = 0 := by
      simp only [b, mul_sub, mul_left_comm _ t, Finset.sum_sub_distrib, ← Finset.mul_sum, ha, hsum,
        mul_zero, sub_zero]
    rwa [Finset.sum_insert hw, hb, mul_zero, zero_add] at hi
  obtain ⟨y, hy, hu, hy'⟩ := hC b hb'
  have hf : |(⌊t⌋:ℝ) - t| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [Int.floor_le t, Int.lt_floor_add_one t]
  refine ⟨y * x^⌊t⌋, mul_ne_zero hy (zpow_ne_zero _ hx), ?_, fun v hv => ?_⟩
  · intro v hv
    rw [map_mul, map_zpow₀, he v hv, hu v (fun hv' => hv (Finset.mem_insert_of_mem hv')), one_zpow, one_mul]
  have hc' : |Real.log (placesAbs v y) - b v| ≤ C := by
    rcases Finset.mem_insert.mp hv with h | h
    · simpa only [h, hu w hw, hb, Real.log_one, sub_zero, abs_zero] using hc
    exact hy' v h
  have hd : |l v| ≤ D := Finset.single_le_sum (fun u _ => abs_nonneg (l u)) hv
  rw [map_mul, Real.log_mul ((placesAbs v).pos hy).ne' ((placesAbs v).pos (zpow_ne_zero _ hx)).ne',
    map_zpow₀, Real.log_zpow]
  calc
    _ = |(Real.log (placesAbs v y) - b v) + ((⌊t⌋:ℝ) - t) * l v| := by congr 1; unfold b l; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hc' (by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hf).trans hd))

/-- One scalar approximates all coordinates. The error bound depends
only on the set of places, the field and the normalization. -/
theorem s_unit_approx (s : Finset (Places K)) (hs : atInfinity K ⊆ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Places K → ℝ, (∑ v ∈ s, weight v * a v) = 0 →
      ∃ x : K, x ≠ 0 ∧ (∀ v ∉ s, placesAbs v x = 1) ∧ ∀ v ∈ s, |Real.log (placesAbs v x) - a v| ≤ C := by
  classical
  have h (u : Finset (Places K)) : Approximates (u ∪ atInfinity K) := by
    induction u using Finset.induction_on with
    | empty => simpa only [Finset.empty_union] using units_approx (K := K)
    | insert w t hw ih =>
      rw [Finset.insert_union]
      exact add_place Finset.subset_union_right ih w
  change Approximates s
  simpa only [Finset.union_eq_left.mpr hs] using h s

/-- Negative weighted growth becomes simultaneous exponential decay
after multiplication by a common scalar of at most exponential size. -/
theorem s_unit_balance (s : Finset (Places K)) (hs : atInfinity K ⊆ s) (a : Places K → ℝ)
    (ha : (∑ v ∈ s, weight v * a v) < 0) :
    ∃ η M : ℝ, 0 < η ∧ 0 ≤ M ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∃ x : K, x ≠ 0 ∧ (∀ v ∉ s, placesAbs v x = 1) ∧ ∀ v ∈ s,
        placesAbs v x * Real.exp (a v)^n ≤ Real.exp (-η)^n ∧ placesAbs v x ≤ Real.exp M^n := by
  let B := ∑ v ∈ s, weight v
  have hB : 0 < B := by
    refine zero_lt_one.trans_le ?_
    rw [← sum_weight_atInfinity K]
    exact Finset.sum_le_sum_of_subset_of_nonneg hs fun v _ _ => (weight_pos v).le
  let η := -(∑ v ∈ s, weight v * a v) / (2 * B)
  have hη : 0 < η := div_pos (neg_pos.mpr ha) (by positivity)
  let b v := -a v - 2*η
  have hb : ∑ v ∈ s, weight v * b v = 0 := by
    simp only [b, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
    change -(∑ v ∈ s, weight v * a v) - B * (2*η) = 0
    rw [← mul_assoc, mul_comm B, show (2*B) * η = _ from mul_div_cancel₀ _ (by positivity), sub_self]
  obtain ⟨C, _, hC⟩ := s_unit_approx s hs
  obtain ⟨N, hN⟩ := exists_nat_gt (C/η)
  let M := ∑ v ∈ s, |a v|
  refine ⟨η, M, hη, Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hc : C ≤ (n:ℝ) * η := (div_le_iff₀ hη).mp (hN.le.trans (Nat.cast_le.mpr hn))
  obtain ⟨x, hx, hfar, he⟩ := hC (fun v => b v * n) (by simp only [← mul_assoc, ← Finset.sum_mul, hb, zero_mul])
  refine ⟨x, hx, hfar, fun v hv => ?_⟩
  have hp := (placesAbs v).pos hx
  have he' := (abs_le.mp (he v hv)).2
  change Real.log (placesAbs v x) - (-a v - 2*η) * n ≤ C at he'
  have hl : Real.log (placesAbs v x) + n * a v ≤ n * -η := by linarith only [he', hc]
  have hm : -a v ≤ M := (neg_le_abs _).trans (Finset.single_le_sum (fun u _ => abs_nonneg (a u)) hv)
  have hl' : Real.log (placesAbs v x) ≤ n * M := by
    linarith only [hl, mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n), mul_nonneg (Nat.cast_nonneg n) hη.le]
  constructor
  · simpa only [Real.exp_add, Real.exp_log hp, Real.exp_nat_mul] using Real.exp_le_exp.mpr hl
  simpa only [Real.exp_log hp, Real.exp_nat_mul] using Real.exp_le_exp.mpr hl'

end
end ZilberPink.Spectrum.Scaled

/-!
## A tile from failure of height exclusion

In §A3 of OpenAI's *Adelic comparison for tensors and Hodge
filtrations*, a common scalar balances the errors of one sufficiently
large tensor power. A single rational frequency splits the low-norm
and low-price ranges. The price bounds omit vanishing constituents.
-/

namespace ZilberPink.Spectrum.Scaled
open Tensor Filter
noncomputable section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {K : Type*} [Field K]
  (f : Tensor κ K →+* ℝ)

def tilePrice (W : ℝ) (T : Raw κ K) := W * Real.log (f (ofRaw T))

structure BalancedTile [NumberField K] [Scaling K] (W w : ℝ) (s : Finset (Places K))
    (T : Raw κ K) (α : ℚ) : Prop where
  nonzero : ofRaw T ≠ 0
  outside : ∀ v ∉ s, (placesNorm v).norm T ≤ 1
  pos : 0 < α
  lt_one : α < 1
  split : ∀ v ∈ s, ∃ e z : T.Index → K, e + z = T.val ∧
    (ofRaw {T with val := z} ≠ 0 → tilePrice f W {T with val := z} ≤ tilePrice f W T - 100*w) ∧
    (ofRaw {T with val := e} ≠ 0 → ofRaw {T with val := z} ≠ 0 →
      (1-(α:ℝ)) * tilePrice f W {T with val := e} + (α:ℝ) * tilePrice f W {T with val := z} ≤
        tilePrice f W T - 100*w) ∧
    ∃ E Z : ℝ, (placesNorm v).norm {T with val := e} ≤ Real.exp E ∧
      (placesNorm v).norm {T with val := z} ≤ Real.exp Z ∧ E ≤ -100 ∧ (1-(α:ℝ))*E + (α:ℝ)*Z ≤ -100

variable [Nonempty κ]

open private Raw.scale_restr from ZilberPink.Spectrum.DirectSum in
private theorem scale_eq (A : Raw κ K) (c : K) (hc : c ≠ 0) :
    ofRaw {A with val := fun x => c * A.val x} = ofRaw A :=
  eq_iff.mpr ⟨Raw.scale_restr A _ _ c (fun _ => rfl),
    Raw.scale_restr A _ _ c⁻¹ (fun _ => by simp [hc])⟩

private theorem tile_prices (hf : MonotoneMap (· ≤ ·) f) {W w a d : ℝ} (hW : 0 < W)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ d) (hsize : W + 100*w ≤ a*W*d)
    (T : Raw κ K) (ht : 0 < f (ofRaw T)) (e z : T.Index → K) (heq : e + z = T.val)
    (hz : f (ofRaw {T with val := z}) ≤ Real.exp (Real.log (f (ofRaw T)) - d)) :
    (ofRaw {T with val := z} ≠ 0 → tilePrice f W {T with val := z} ≤ tilePrice f W T - 100*w) ∧
    (ofRaw {T with val := e} ≠ 0 → ofRaw {T with val := z} ≠ 0 →
      (1-a) * tilePrice f W {T with val := e} + a * tilePrice f W {T with val := z} ≤
        tilePrice f W T - 100*w) := by
  let E := {T with val := e}
  let Z := {T with val := z}
  have hp (B : Raw κ K) (hb : ofRaw B ≠ 0) : 0 < f (ofRaw B) :=
    Local.eval_pos f hf ⟨B, (nonzero_iff _).mp hb⟩
  have hz' (h : ofRaw Z ≠ 0) : tilePrice f W Z ≤ tilePrice f W T - W*d := by
    unfold tilePrice
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (hp Z h)).mpr hz) hW.le
  constructor
  · intro h
    refine (hz' h).trans (sub_le_sub_left ?_ _)
    have hh := mul_le_of_le_one_left (mul_nonneg hW.le hd) ha'
    linarith only [hsize, hW, hh]
  intro hne hnz
  have hle : ofRaw E ≤ ofRaw T + ofRaw Z := by
    rw [← scale_eq Z (-1) (neg_ne_zero.mpr one_ne_zero), ← Tensor.plus, restricts]
    refine Raw.restr_of_sum (fun _ => id) (fun _ => id) fun x => ?_
    change e x = T.val x + (-1) * z x
    rw [← heq, Pi.add_apply, neg_one_mul, add_neg_cancel_right]
  have he : tilePrice f W E ≤ tilePrice f W T + W := by
    have h₁ := hf _ _ hle
    rw [map_add] at h₁
    have h₂ : f (ofRaw Z) ≤ f (ofRaw T) :=
      hz.trans ((Real.exp_le_exp.mpr (sub_le_self _ hd)).trans_eq (Real.exp_log ht))
    have h₃ : f (ofRaw E) ≤ Real.exp (Real.log (f (ofRaw T)) + 1) := by
      rw [Real.exp_add, Real.exp_log ht]
      linarith only [h₁, h₂, mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) ht.le]
    unfold tilePrice
    simpa only [mul_add, mul_one] using
      mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (hp E hne)).mpr h₃) hW.le
  refine (add_le_add (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ha'))
    (mul_le_mul_of_nonneg_left (hz' hnz) ha)).trans ?_
  linarith only [hsize, mul_nonneg ha hW.le]

omit [Nonempty κ] in
private theorem tile_norm (F : LocalNorm κ K) (T : Raw κ K) (e z : T.Index → K)
    (heq : e + z = T.val) {B : ℝ} (hT : F.norm T ≤ Real.exp B)
    (he : F.norm {T with val := e} ≤ Real.exp B) :
    F.norm {T with val := z} ≤ Real.exp (B+1) := by
  have hs := F.add T T.val (-e)
  have hn := F.scale {T with val := e} (-1)
  have hn' : F.norm {T with val := -e} = F.norm {T with val := e} := by
    rw [show -e = fun x => (-1:K) * e x from funext fun _ => (neg_one_mul _).symm]
    simpa using hn
  rw [show T.val + (-e) = z by rw [← heq]; abel, hn'] at hs
  rw [Real.exp_add]
  exact hs.trans ((add_le_add hT he).trans (by
    rw [← mul_two]
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp 1]) (Real.exp_nonneg _)))

variable [NumberField K] [Scaling K]

/-- Failure of exclusion gives one scaled power with common format and
frequency at every place, including when a summand vanishes locally. -/
theorem exists_balanced_tile (hf : MonotoneMap (· ≤ ·) f) (W : ℝ) (hW : 0 < W)
    (w : ℝ) (hw : 1 ≤ w) (A : Regular κ K) (s : Finset (Places K)) (hs : atInfinity K ⊆ s)
    (hout : ∀ v ∉ s, (placesNorm v).norm A.val ≤ 1)
    (hfail : ¬ Local.HeightExclusion f placesNorm weight A s 0) :
    ∃ (T : Raw κ K) (α : ℚ), BalancedTile f W w s T α := by
  by_contra! hnot
  apply hfail
  intro δ hδ a ha
  obtain ⟨η, M, hη, hM, hbal⟩ := s_unit_balance s hs a ha
  let B := ∑ v ∈ s, (placesNorm v).norm A.val
  have hB : 0 ≤ B := Finset.sum_nonneg fun v _ => (placesNorm v).nonneg _
  let L := M + B + 1
  have hL : 0 < L := by positivity
  obtain ⟨α, hα, hα'⟩ := exists_rat_btwn (show (0:ℝ) < min 1 (η / (2*(η+L))) by positivity)
  obtain ⟨hα₁, hα₂⟩ := lt_min_iff.mp hα'
  have hlow : (1-(α:ℝ)) * (-η) + α * L ≤ -η/2 := by
    have hh := (lt_div_iff₀ (by positivity)).mp hα₂
    linarith only [hh]
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((W+100*w) / ((α:ℝ)*W*δ)) (200/η))
  filter_upwards [eventually_ge_atTop N, hbal] with n hn hc
  intro hdecomp
  obtain ⟨c, hc, hfar, hc'⟩ := hc
  obtain ⟨hn₁, hn₂⟩ := max_lt_iff.mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hn' : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (Nat.cast_pos.mp (lt_trans (by positivity) hn₁))
  have hsize : W+100*w ≤ (α:ℝ)*W*(δ*n) := by
    have hh := (div_lt_iff₀ (by positivity)).mp hn₁
    linarith only [hh]
  have he' : -η/2 * n ≤ -100 := by linarith only [(div_lt_iff₀ hη).mp hn₂]
  let U := A.val.power n
  let T := {U with val := fun x => c * U.val x}
  have ht : f (ofRaw T) = f (ofRaw A.val)^n := by rw [show ofRaw T = ofRaw U from scale_eq U c hc,
    show ofRaw U = _ from Tensor.power A.val n, map_pow]
  have htp : 0 < f (ofRaw T) := ht.symm ▸ pow_pos (Local.eval_pos f hf A) n
  have hnorm v : (placesNorm v).norm T = placesAbs v c * (placesNorm v).norm A.val^n := by
    rw [show (placesNorm v).norm T = _ from (placesNorm v).scale U c, placesNorm_a, LocalNorm.power]
  apply hnot T α
  refine ⟨fun hh => by simp [hh] at htp, ?_, Rat.cast_pos.mp hα, by exact_mod_cast hα₁, ?_⟩
  · intro v hv
    rw [hnorm, hfar v hv, one_mul]
    exact pow_le_one₀ ((placesNorm v).nonneg _) (hout v hv)
  intro v hv
  obtain ⟨e, z, heq, hz, he⟩ := hdecomp v hv
  let e' : T.Index → K := fun x => c * e x
  let z' : T.Index → K := fun x => c * z x
  have hsum : e' + z' = T.val := funext fun x => (mul_add _ _ _).symm.trans
    (congrArg (c * ·) (congrFun heq.symm x))
  have hprice : f (ofRaw {T with val := z'}) ≤ Real.exp (Real.log (f (ofRaw T)) - δ*n) := by
    rw [show ofRaw {T with val := z'} = ofRaw {U with val := z} from scale_eq {U with val := z} c hc,
      ht, Real.log_pow, mul_comm δ, ← mul_sub, Real.exp_nat_mul]
    exact hz
  obtain ⟨h₁, h₂⟩ := tile_prices f hf hW hα.le hα₁.le (by positivity) hsize T htp e' z' hsum hprice
  have hen : (placesNorm v).norm {T with val := e'} ≤ Real.exp (-η*n) := by
    rw [show (placesNorm v).norm {T with val := e'} = _ from (placesNorm v).scale {U with val := e} c,
      placesNorm_a, mul_comm (-η), Real.exp_nat_mul]
    exact (mul_le_mul_of_nonneg_left he ((placesAbs v).nonneg c)).trans (hc' v hv).1
  have htn : (placesNorm v).norm T ≤ Real.exp ((M+B)*n) := by
    have hb : (placesNorm v).norm A.val ≤ B :=
      Finset.single_le_sum (fun u _ => (placesNorm u).nonneg A.val) hv
    rw [hnorm, mul_comm (M+B), Real.exp_nat_mul, Real.exp_add, mul_pow]
    exact mul_le_mul (hc' v hv).2 (pow_le_pow_left₀ ((placesNorm v).nonneg _)
      (hb.trans (by linarith only [Real.add_one_le_exp B])) n)
      (pow_nonneg ((placesNorm v).nonneg _) _) (by positivity)
  refine ⟨e', z', hsum, h₁, h₂, -η*n, L*n, hen, ?_, ?_, ?_⟩
  · have heB := hen.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (show -η ≤ M+B by linarith only [hη,hM,hB]) (Nat.cast_nonneg n)))
    refine (tile_norm (placesNorm v) T e' z' hsum htn heB).trans (Real.exp_le_exp.mpr ?_)
    unfold L
    linarith only [hn']
  · linarith only [he']
  linarith only [he', mul_le_mul_of_nonneg_right hlow (Nat.cast_nonneg n)]

end
end ZilberPink.Spectrum.Scaled
