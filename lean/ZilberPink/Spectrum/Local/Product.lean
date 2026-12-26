import ZilberPink.Spectrum.Local.Decomposition
import ZilberPink.Spectrum.Splitting
import ZilberPink.Spectrum.Local.Selection

/-!
# The weighted cost on sums of relabeled arrays

The spectral value and the local norm each grow by at most the
number of terms. Their exponents sum to one, so the same is true
of the weighted cost.

See OpenAI, *Adelic comparison for tensors and Hodge filtrations*,
§§A3 and A7–A8. The optional additive bonus strengthens the
height hypothesis. It is proved separately for two legs.
-/

namespace ZilberPink.Spectrum.Local
open Tensor
open private eval_nonneg norm_zero from ZilberPink.Spectrum.Local.Cost
noncomputable section

private theorem sum_bound {E α : Type*} [AddCommMonoid E] (g : E → ℝ)
    (hz : g 0 = 0) (ha : ∀ x y, g (x+y) ≤ g x + g y) (s : Finset α)
    (u : α → E) (z : ℝ) (h : ∀ i ∈ s, g (u i) = z) :
    g (∑ i ∈ s, u i) ≤ s.card * z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hz]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_ * _)]
    exact (ha _ _).trans (add_le_add (h i (by simp)).le (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Field K]
  (f : Tensor ι K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f) (F : LocalNorm ι K)
  {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
include hf hq hq'

theorem cost_sum {α : Type*} (A : Raw ι K) (s : Finset α) (u : α → A.Index → K)
    (he : ∀ i ∈ s, ∀ j ∈ s, Raw.Relabel {A with val := u i} {A with val := u j}) :
    cost f F q {A with val := ∑ i ∈ s, u i} ≤ ∑ i ∈ s, cost f F q {A with val := u i} := by
  let T (v : A.Index → K) := {A with val := v}
  have hz : F.norm (T 0) = 0 := norm_zero F _ rfl
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [Finset.sum_empty,cost]
    rw [show F.norm {A with val := 0} = 0 from hz, Real.zero_rpow hq.ne',mul_zero]
  have hn : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  obtain ⟨i,hi⟩ := hs
  let B := T (u i)
  let C := T (∑ j ∈ s, u j)
  have ht (j) (hj : j ∈ s) : (T (u j)).Relabel B := he _ hj _ hi
  have hnorm : F.norm C ≤ s.card * F.norm B :=
    sum_bound (fun v => F.norm (T v)) hz (F.add A) s u _ (fun j hj => (ht j hj).elim (F.reindex _ _))
  have hval : f (ofRaw C) ≤ s.card * f (ofRaw B) := by
    refine sum_bound (fun v => f (ofRaw (T v))) ?_ ?_ s u _
      (fun j hj => congrArg f (eq_iff.mpr (ht j hj).same))
    · dsimp only
      rw [eq_iff.mpr ((T 0).zero_iff.mpr (fun _ => rfl)), Tensor.zero, map_zero]
    intro v w
    have h : (T (v+w)).Restr ((T v).plus (T w)) :=
      Raw.restr_of_sum (fun _ => id) (fun _ => id) (fun _ => rfl)
    simpa only [plus,map_add] using hf _ _ (restricts.mpr h)
  have heq : ∑ j ∈ s, cost f F q (T (u j)) = s.card * cost f F q B := by
    rw [Finset.sum_congr rfl (fun j hj => cost_relabel f F q (ht j hj)),Finset.sum_const,nsmul_eq_mul]
  change cost f F q C ≤ ∑ j ∈ s, cost f F q (T (u j))
  rw [heq]
  have h₁ := Real.rpow_le_rpow (eval_nonneg f hf C) hval (sub_nonneg.mpr hq')
  have h₂ := Real.rpow_le_rpow (F.nonneg C) hnorm hq.le
  unfold cost
  refine (mul_le_mul h₁ h₂ (Real.rpow_nonneg (F.nonneg C) _)
    (Real.rpow_nonneg (mul_nonneg hn.le (eval_nonneg f hf B)) _)).trans_eq ?_
  rw [Real.mul_rpow hn.le (eval_nonneg f hf B), Real.mul_rpow hn.le (F.nonneg B),
    mul_mul_mul_comm, ← Real.rpow_add hn,sub_add_cancel, Real.rpow_one]

theorem cost_orbitCost : OrbitCost (cost f F q) where
  one := cost_one f F q
  nonneg := cost_nonneg f hf F q
  times := cost_times f hf F q
  relabel := cost_relabel f F q
  sum := cost_sum f hf F hq hq'

end
end ZilberPink.Spectrum.Local

/-!
## Splitting by spectral value

In a short decomposition collect terms of low spectral value
in one array. The sum of the costs bounds the local norm of
the remaining array, without a further loss in the number of terms.
-/

namespace ZilberPink.Spectrum.Local
open Tensor Filter
open private eval_nonneg norm_zero from ZilberPink.Spectrum.Local.Cost
noncomputable section

private theorem sum_rpow {E α : Type*} [AddCommMonoid E] (g : E → ℝ)
    (hz : g 0 = 0) (hn : ∀ x, 0 ≤ g x) (ha : ∀ x y, g (x+y) ≤ g x + g y)
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (s : Finset α) (u : α → E) :
    g (∑ i ∈ s, u i)^q ≤ ∑ i ∈ s, g (u i)^q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hz,Real.zero_rpow hq.ne']
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (Real.rpow_le_rpow (hn _) (ha _ _) hq.le).trans
      ((Real.rpow_add_le_add_rpow (hn _) (hn _) hq.le hq').trans (add_le_add le_rfl ih))

variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Field K]
  (f : Tensor ι K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f) (F : LocalNorm ι K)
  {q : ℝ} (hq : 0 < q) (hq' : q < 1)
include hf hq hq'

private theorem split_decomposition (A : Raw ι K) {m : ℕ} {v z : ℝ} (hz : 0 < z)
    (h : Decomposition (cost f F q) A m v) :
    ∃ E Z : A.Index → K, A.val = E+Z ∧ f (ofRaw {A with val := Z})^(1-q) ≤ m*z ∧
      F.norm {A with val := E}^q ≤ v/z := by
  obtain ⟨u,hu,hle⟩ := h
  let T (w : A.Index → K) := {A with val := w}
  let g (w) := f (ofRaw (T w))
  let S := Finset.univ.filter (fun i => g (u i)^(1-q) ≤ z)
  have h₀ : g 0 = 0 := by
    unfold g
    rw [eq_iff.mpr ((T 0).zero_iff.mpr (fun _ => rfl)),Tensor.zero,map_zero]
  have ha (w w') : g (w+w') ≤ g w + g w' := by
    have h : (T (w+w')).Restr ((T w).plus (T w')) :=
      Raw.restr_of_sum (fun _ => id) (fun _ => id) (fun _ => rfl)
    simpa only [g,plus,map_add] using hf _ _ (restricts.mpr h)
  refine ⟨∑ i ∈ Sᶜ, u i, ∑ i ∈ S, u i, ?_, ?_, ?_⟩
  · exact hu.trans (Finset.sum_compl_add_sum S u).symm
  · have hg := sum_rpow g h₀ (fun _ => eval_nonneg f hf _) ha
      (sub_pos.mpr hq') (sub_le_self _ hq.le) S u
    refine (hg.trans (Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hz.le
    exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin _)
  have hn := sum_rpow (fun w => F.norm (T w)) (norm_zero F (T 0) rfl) (fun _ => F.nonneg _)
    (F.add A) hq hq'.le Sᶜ u
  apply hn.trans
  rw [le_div_iff₀' hz,Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Sᶜ, cost f F q (T (u i)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : z < g (u i)^(1-q) := by simpa [S] using hi
      exact mul_le_mul_of_nonneg_right hi'.le (Real.rpow_nonneg (F.nonneg _) _)
    _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => cost_nonneg f hf F q _)).trans hle

/-- At any rate above the regularized cost, all sufficiently
large powers split into terms with low norm and low spectral value. -/
theorem height_split (A : Regular ι K) {z u v : ℝ}
    (hz : 0 < z) (hu : 1 < u) (hv : rate (r (cost f F q)) A < v) :
    ∀ᶠ n : ℕ in atTop, ∃ E Z : (A.val.power n).Index → K, (A.val.power n).val = E+Z ∧
      f (ofRaw {A.val.power n with val := Z})^(1-q) ≤ (u*z)^n ∧
      F.norm {A.val.power n with val := E}^q ≤ (v/z)^n := by
  have h := short_of_rate_lt (cost_orbitCost f hf F hq hq'.le) (valid_weighted f hf F hq hq'.le) A hu hv
  filter_upwards [h] with n hn
  obtain ⟨m,hm,hd⟩ := hn
  obtain ⟨E,Z,he,hg,hF⟩ := split_decomposition f hf F hq hq' _ (pow_pos hz n) hd
  rw [mul_pow,div_pow]
  exact ⟨E,Z,he,hg.trans (mul_le_mul_of_nonneg_right hm (pow_nonneg hz.le _)),hF⟩

end
end ZilberPink.Spectrum.Local

/-!
## The product inequality from an adelic height bound

Use logarithms in units of the total width. The height
exclusion is a hypothesis. A sum below the prescribed threshold
would give forbidden simultaneous decompositions at all
places in the finite sum, including zero error or remainder.
-/

namespace ZilberPink.Spectrum.Local
open Tensor Filter
noncomputable section
variable {ι : Type} {K V : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  (f : Tensor ι K →+* ℝ) (F : V → LocalNorm ι K) (w : V → ℝ)

def HeightExclusion (A : Regular ι K) (s : Finset V) (b : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ a : V → ℝ, (∑ v ∈ s, w v * a v) < b →
    ∀ᶠ n : ℕ in atTop, ¬ ∀ v ∈ s, ∃ E Z : (A.val.power n).Index → K,
      (A.val.power n).val = E + Z ∧
      f (ofRaw {A.val.power n with val := Z}) ≤ Real.exp (Real.log (f (ofRaw A.val)) - δ)^n ∧
      (F v).norm {A.val.power n with val := E} ≤ Real.exp (a v)^n

def geometric (q : ℝ) (A : Regular ι K) : ℝ := (1-q) * Real.log (f (ofRaw A.val))

def costsAt (q : ℝ) (v : V) : Raw ι K → ℝ := r (cost f (F v) q)

private theorem remove_exponent (x a : ℝ) {t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (n : ℕ)
    (h : x^t ≤ Real.exp (a*t)^n) : x ≤ Real.exp a ^ n := by
  apply (Real.rpow_le_rpow_iff hx (pow_nonneg (Real.exp_pos _).le _) ht).mp
  rw [← Real.exp_nat_mul, ← Real.exp_mul, mul_assoc, Real.exp_nat_mul]
  exact h

variable [Nonempty ι] (hf : MonotoneMap (· ≤ ·) f)
include hf

theorem eval_pos (A : Regular ι K) : 0 < f (ofRaw A.val) := by
  have h := hf _ _ (Tensor.bounded.one ((Tensor.nonzero_iff _).mpr A.2))
  exact (show 0 < f 1 by simp).trans_le h

theorem geometric_add (q : ℝ) (A B : Regular ι K) :
    geometric f q (A.times B) = geometric f q A + geometric f q B := by
  simp only [geometric, Regular.times, Tensor.times, map_mul,
    Real.log_mul (eval_pos f hf A).ne' (eval_pos f hf B).ne', mul_add]

variable {q : ℝ} (hq : 0 < q) (hq' : q < 1)
include hq hq'

theorem partial_sum (A : Regular ι K) (s : Finset V) {b : ℝ} (h : HeightExclusion f F w A s b) :
    b*q ≤ ∑ v ∈ s, w v * (Real.log (rate (costsAt f F q v) A) - geometric f q A) := by
  let g := geometric f q A
  let p (v : V) := Real.log (rate (costsAt f F q v) A)
  by_contra! hn
  have small : ∃ d : ℝ, 0 < d ∧ (∑ v ∈ s, w v * (p v - g + 3*d)) < b*q := by
    let L (d : ℝ) := ∑ v ∈ s, w v * (p v - g + 3*d)
    have hc : Continuous L := by unfold L; fun_prop
    have hl : L 0 < b*q := by simpa [L, p, g] using hn
    have hev : ∀ᶠ x in nhdsWithin (0:ℝ) (Set.Ioi 0), L x < b*q :=
      (hc.continuousAt.eventually (gt_mem_nhds hl)).filter_mono nhdsWithin_le_nhds
    exact (eventually_mem_nhdsWithin.and hev).exists
  obtain ⟨d, hd, hd'⟩ := small
  let a (v) := (p v - g + 3*d) / q
  have ha : (∑ v ∈ s, w v * a v) < b := by
    simp only [a, ← mul_div_assoc, ← Finset.sum_div]
    exact (div_lt_iff₀ hq).mpr hd'
  let δ := d / (1-q)
  have hδ : 0 < δ := div_pos hd (sub_pos.mpr hq')
  have bad := h δ hδ a ha
  have every (v : V) : ∀ᶠ n : ℕ in atTop, ∃ E Z : (A.val.power n).Index → K,
      (A.val.power n).val = E + Z ∧
      f (ofRaw {A.val.power n with val := Z}) ≤ Real.exp (Real.log (f (ofRaw A.val)) - δ)^n ∧
      (F v).norm {A.val.power n with val := E} ≤ Real.exp (a v)^n := by
    have hv : rate (r (cost f (F v) q)) A < Real.exp (p v+d) := by
      rw [← Real.exp_log (rate_pos _ A)]
      exact Real.exp_lt_exp.mpr (lt_add_of_pos_right _ hd)
    have hs := height_split f hf (F v) hq hq' A (Real.exp_pos (g-2*d)) (Real.one_lt_exp_iff.mpr hd) hv
    filter_upwards [hs] with n hdec
    obtain ⟨E, Z, heq, hz, he⟩ := hdec
    refine ⟨E, Z, heq, ?_, ?_⟩
    · refine remove_exponent _ _ (by simpa using hf _ _ (Tensor.bounded.zero _)) (sub_pos.mpr hq') n ?_
      have hh : (Real.log (f (ofRaw A.val)) - δ)*(1-q) = d + (g-2*d) := by
        rw [sub_mul, show δ*(1-q) = d from div_mul_cancel₀ _ (sub_pos.mpr hq').ne']
        unfold g geometric
        ring
      rwa [hh, Real.exp_add]
    refine remove_exponent _ _ ((F v).nonneg _) hq n ?_
    have hh : a v*q = (p v+d) - (g-2*d) := by
      unfold a
      rw [div_mul_cancel₀ _ hq.ne']
      ring
    rwa [hh, Real.exp_sub]
  have good := (eventually_all_finset s).mpr (fun v _ => every v)
  obtain ⟨_, hn, hi⟩ := (bad.and good).exists
  exact hn hi

theorem rate_upper (v : V) (A : Regular ι K) :
    Real.log (rate (costsAt f F q v) A) ≤ geometric f q A + q * Real.log ((F v).norm A.val) := by
  obtain ⟨ψ, hψ⟩ := (envelope (valid_weighted f hf (F v) hq hq'.le) A).1
  have hr : rate (costsAt f F q v) A ≤ cost f (F v) q A.val := by
    change ψ.value A = _ at hψ
    rw [costsAt, ← hψ, ← ψ.applies]
    exact ((ψ.bounds (valid_weighted f hf (F v) hq hq'.le) _).2).trans
      (r_le _ (cost_nonneg f hf _ _))
  have ha := eval_pos f hf A
  have hb := ((F v).pos _).mpr A.property
  refine (Real.log_le_log (rate_pos _ _) hr).trans_eq ?_
  rw [cost, Real.log_mul (Real.rpow_pos_of_pos ha _).ne' (Real.rpow_pos_of_pos hb _).ne',
    Real.log_rpow ha, Real.log_rpow hb, geometric]

open MeasureTheory

/-- A single distribution satisfies the partial product
inequalities for all arrays and all finite admissible place sets. -/
theorem product_distribution [MeasurableSpace (Samples (costsAt f F q))]
    [BorelSpace (Samples (costsAt f F q))] (hw : ∀ v, 0 ≤ w v) (s₀ : Finset V)
    (b : Regular ι K → ℝ) (hb : ∀ A B, b (A.times B) = b A + b B)
    (hh : ∀ A : Regular ι K, ∀ s : Finset V, s₀ ⊆ s → (∀ v ∉ s, (F v).norm A.val ≤ 1) →
      HeightExclusion f F w A s (b A)) :
    ∃ μ : ProbabilityMeasure (Samples (costsAt f F q)),
      ∀ A : Regular ι K, ∀ s : Finset V, s₀ ⊆ s → (∀ v ∉ s, (F v).norm A.val ≤ 1) →
      b A * q ≤ ∫ ψ, ∑ v ∈ s, w v * (Real.log ((ψ v).value A) - geometric f q A)
        ∂(μ : Measure (Samples (costsAt f F q))) := by
  classical
  let P := {i : Test V ι K | i.bonus = b i.array * q ∧ s₀ ⊆ i.places ∧ ∀ v ∉ i.places, (F v).norm i.array.val ≤ 1}
  have hj (i) (hi : i ∈ P) (j) (hj : j ∈ P) : i.join j ∈ P := by
    refine ⟨by simp only [Test.join, hi.1, hj.1, hb, add_mul], hi.2.1.trans Finset.subset_union_left, fun v hv => ?_⟩
    change v ∉ i.places ∪ j.places at hv
    simp only [Finset.mem_union, not_or] at hv
    change (F v).norm (i.array.val.times j.array.val) ≤ 1
    rw [(F v).times]
    exact mul_le_one₀ (hi.2.2 v hv.1) ((F v).nonneg _) (hj.2.2 v hv.2)
  have ho (i) (hi : i ∈ P) : i.omitted (costsAt f F q) (geometric f q) := by
    intro v hv
    apply (rate_upper f F hf hq hq' v i.array).trans
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hq.le
      (Real.log_nonpos ((F v).nonneg _) (hi.2.2 v hv)))
  have hp (i) (hi : i ∈ P) : 0 ≤ i.threshold (costsAt f F q) w (geometric f q) := by
    rw [Test.threshold, hi.1, sub_nonneg]
    exact partial_sum f F w hf hq hq' _ _ (hh _ _ hi.2.1 hi.2.2)
  obtain ⟨μ, hμ⟩ := simultaneous (R := costsAt f F q) (fun v => valid_weighted f hf (F v) hq hq'.le)
    hw (geometric_add f hf q) P hj ho hp
  refine ⟨μ, fun A s hs hi => ?_⟩
  have hv (v) : ValidCost (costsAt f F q v) := valid_weighted f hf (F v) hq hq'.le
  haveI (v : V) : CompactSpace (Character (costsAt f F q v)) := Character.compact (hv v)
  let i : Test V ι K := ⟨s, A, b A * q⟩
  have hz := hμ i ⟨rfl, hs, hi⟩
  have hc := i.continuous w (geometric f q) hv
  have hm := hc.integrable_of_hasCompactSupport (μ := (μ : Measure _))
    (HasCompactSupport.of_compactSpace _)
  have hh (ψ : Samples (costsAt f F q)) : ∑ v ∈ s, w v * (Real.log ((ψ v).value A) - geometric f q A) =
      i.margin (costsAt f F q) w (geometric f q) ψ + b A * q := (sub_add_cancel _ _).symm
  simp_rw [hh]
  rw [integral_add hm (integrable_const _), integral_const, probReal_univ, one_smul]
  exact le_add_of_nonneg_left hz

end
end ZilberPink.Spectrum.Local
