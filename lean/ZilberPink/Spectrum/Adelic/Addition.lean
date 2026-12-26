import ZilberPink.Spectrum.Adelic.Operators
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.Real.Lemmas
import ZilberPink.Spectrum.Adelic.Labels

/-!
# Local prices on a fixed configuration

The chart limit inherits the bounds on entries and coordinate
projections. A reciprocal power satisfying the triangle
inequality gives a local price in the normalized units.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open Tensor Local
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (z : Evaluation F τ) (ht : 0 < τ) (C : Config ℂ) (v : Places K)

abbrev price (A : Raw C.leg K) := z.val.val C v A

theorem nonneg (A : Raw C.leg K) : 0 ≤ z.price C v A := (z.val.property C v A).1

include ht

theorem price_zero (A : Raw C.leg K) : z.price C v A = 0 ↔ A.val = 0 := by
  let N : LocalNorm C.leg K := Scaled.placesNorm v
  obtain ⟨hn,hu,hl⟩ := z.val.property C v A
  constructor
  · intro h
    funext i
    by_contra hi
    have hp := (Real.rpow_pos_of_pos (N.a.pos hi) τ).trans_le (hl i)
    exact hp.ne' h
  intro h
  have he : N.norm A = 0 := le_antisymm (not_lt.mp fun hp => by
    obtain ⟨i,hi⟩ := (N.pos A).mp hp
    exact hi (congrFun h i)) (N.nonneg A)
  change z.price C v A ≤ Real.exp (F.prices C (ofRaw A)) * N.norm A ^ τ at hu
  rw [he,Real.zero_rpow ht.ne',mul_zero] at hu
  exact le_antisymm hu hn

theorem project (A : Raw C.leg K) (i : C.leg) (b : A.site i → Bool) :
    z.price C v (mask A i b) ≤ z.price C v A := by
  refine inherit F τ (isClosed_le (continuous_coordinate C v (mask A i b))
    (continuous_coordinate C v A)) (sites C) ?_ z
  rintro u ⟨c,ψ,hc,_,hu⟩
  obtain ⟨f,hf⟩ := hc.factors F (inside_sites C)
  change u.val C v (mask A i b) ≤ u.val C v A
  rw [hu C f hf,hu C f hf]
  let P := weightedPrice c.eval c.mono (Scaled.placesNorm v) (c.q_pos τ ht) (c.q_lt τ ht).le (ψ v)
    (mask_places v)
  exact Real.rpow_le_rpow (P.nonneg (Raw.merge f (mask A i b)))
    (P.project (Raw.merge f A) (f i) (fun x => b (x ⟨i,rfl⟩))) (add_pos c.pos ht).le

variable (hw : 0 ≤ W C) (e : ℝ) (he : W C + τ ≤ e)
include hw he

private theorem upper (A : Raw C.leg K) :
    z.price C v A ^ e⁻¹ ≤ (Fintype.card A.Index : ℝ)^(1-τ/e) * (Scaled.placesNorm v).norm A ^ (τ/e) := by
  let N : LocalNorm C.leg K := Scaled.placesNorm v
  have he' := (add_pos_of_nonneg_of_pos hw ht).trans_le he
  by_cases hA : A.val = 0
  · rw [(z.price_zero ht C v A).mpr hA, Real.zero_rpow (inv_ne_zero he'.ne')]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (N.nonneg A) _)
  have hc : (1:ℝ) ≤ Fintype.card A.Index := by
    obtain ⟨i,_⟩ := Function.ne_iff.mp hA
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have hp := log_mono (F.eval C) (fun _ _ h => F.mono C _ _ (blocked_of_le h))
    (restricts.mpr A.restr_diagonal)
  rw [Tensor.diagonal,map_natCast] at hp
  have hg : Real.exp (F.prices C (ofRaw A)) ≤ (Fintype.card A.Index : ℝ)^(e-τ) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hc),Real.exp_le_exp,mul_comm (Real.log _)]
    exact (mul_le_mul_of_nonneg_left hp hw).trans
      (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr he) (Real.log_nonneg hc))
  have hh := (z.val.property C v A).2.1.trans
    (mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg (N.nonneg A) τ))
  refine (Real.rpow_le_rpow (z.nonneg C v A) hh (inv_nonneg.mpr he'.le)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (N.nonneg A) _),
    ← Real.rpow_mul (Nat.cast_nonneg _),← Real.rpow_mul (N.nonneg A),← div_eq_mul_inv,
    ← div_eq_mul_inv,sub_div,div_self he'.ne']

def softened
    (h : ∀ (A : Raw C.leg K) (x y : A.Index → K),
      z.price C v (A.replace (x+y))^e⁻¹ ≤ z.price C v (A.replace x)^e⁻¹ + z.price C v (A.replace y)^e⁻¹) :
    Local.Price (Scaled.placesNorm (ι:=C.leg) v) (τ/e) where
  val A := z.price C v A ^ e⁻¹
  nonneg A := Real.rpow_nonneg (z.nonneg C v A) _
  lower A x := by
    have hn := (Scaled.placesNorm (ι:=C.leg) v).a.nonneg (A.val x)
    rw [div_eq_mul_inv,Real.rpow_mul hn]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hn _) ((z.val.property C v A).2.2 x)
      (inv_nonneg.mpr ((add_nonneg hw ht.le).trans he))
  upper := z.upper ht C v hw e he
  one := by rw [price,z.one ht,Real.one_rpow]
  relabel h := congrArg (· ^ e⁻¹) (z.relabel ht C v h)
  times A B := by
    change z.val.val C v _ ^ e⁻¹ = _
    rw [z.times ht,Real.mul_rpow (z.nonneg C v A) (z.nonneg C v B)]
  scale A b := by
    have hn := (Scaled.placesAbs v).nonneg b
    change z.val.val C v _ ^ e⁻¹ = _
    rw [z.scale ht,Real.mul_rpow (Real.rpow_nonneg hn _) (z.nonneg C v A),← Real.rpow_mul hn,
      Scaled.placesNorm_a,div_eq_mul_inv]
  add := h
  project A i b := Real.rpow_le_rpow (z.nonneg C v _) (z.project ht C v A i b)
    (inv_nonneg.mpr ((add_nonneg hw ht.le).trans he))

end
end ZilberPink.Spectrum.Adelic.Evaluation

/-!
## Folding the two tags on one leg

The local map takes a weighted sum of the two copies of each
basis index. Its Euclidean operator norm is at most the length
of the pair of weights. At a finite place the unweighted fold
is a contraction.
-/

namespace ZilberPink.Spectrum.Adelic.Operator
noncomputable section
variable {K : Type*} [Field K] {I : Type} [Fintype I]

open Classical in
def fold (a b : K) (x : I) : I ⊕ I → K :=
  Sum.elim (fun y => if y = x then a else 0) (fun y => if y = x then b else 0)

private theorem fold_at (a b : K) (u : I ⊕ I → K) (x : I) :
    act (fold a b) u x = a * u (.inl x) + b * u (.inr x) := by
  classical
  change ∑ y, fold a b x y * u y = _
  rw [Fintype.sum_sum_type]
  simp [fold,ite_mul]

theorem fold_sum [DecidableEq I] (X : Raw I K) (w : X.Index → K) (a b : K) (x : X.Index) :
    (X.plus (X.replace w)).eval (fun i => fold a b (x i)) =
      a ^ Fintype.card I * X.val x + b ^ Fintype.card I * w x := by
  classical
  have he (u : X.Index → K) (c : K) :
      (X.replace u).eval (fun i y => if y = x i then c else 0) = c ^ Fintype.card I * u x := by
    change ∑ y : X.Index, (∏ i, if y i = x i then c else 0) * u y = _
    simp [Fintype.prod_ite_zero, ← funext_iff,ite_mul]
  rw [Raw.eval_plus]
  exact congrArg₂ (· + ·) (he X.val a) (he w b)

variable [NumberField K] [Scaling K]

theorem fold_infinite (v : NumberField.InfinitePlace K) (a b : K) :
    Bound (.inl v) (fold (I:=I) a b)
      (Real.sqrt ((Scaled.placesAbs (.inl v) a)^2 + (Scaled.placesAbs (.inl v) b)^2)) := by
  intro u
  let σ := v.embedding
  have he (c : K) : Scaled.placesAbs (.inl v) c = ‖σ c‖ := (v.norm_embedding_eq c).symm
  rw [he,he,Real.sq_sqrt (by positivity),Fintype.sum_sum_type,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [fold_at,map_add,map_mul,map_mul]
  let z := σ (u (.inl x))
  let w := σ (u (.inr x))
  have h := norm_add_le (σ a * z) (σ b * w)
  rw [norm_mul,norm_mul] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  change (‖σ a‖ * ‖z‖ + ‖σ b‖ * ‖w‖)^2 ≤ (‖σ a‖^2 + ‖σ b‖^2) * (‖z‖^2 + ‖w‖^2)
  nlinarith only [sq_nonneg (‖σ a‖ * ‖w‖ - ‖σ b‖ * ‖z‖)]

theorem fold_finite (v : NumberField.FinitePlace K) : Bound (.inr v) (fold (I:=I) 1 1) 1 := by
  intro u r _ hu y
  rw [fold_at,one_mul,one_mul,one_mul]
  exact (Scaled.ultra v _ _).trans (max_le (hu _) (hu _))

end
end ZilberPink.Spectrum.Adelic.Operator

/-!
## From a direct sum to an ordinary sum

Apply the same two weights to the direct sum tags at every
leg. For the continuity estimate of §A9 in OpenAI, *Adelic
comparison for tensors and Hodge filtrations*, the weights
may be varied at infinity. At finite places no weights are needed.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
  {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
  (z : Evaluation F τ) (ht : 0 < τ) (hw : ∀ D, 0 ≤ W D) (C : Config ℂ)
include ht hw

private theorem fold_bound (v : Places K) (X : Raw C.leg K) (w : X.Index → K) (a b : K)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, Operator.Bound v (Operator.fold (I:=X.site i) a b) r) :
    let n := Fintype.card C.leg
    z.val.val C v (X.replace (fun i => a^n * X.val i + b^n * w i)) ≤
      z.val.val C v (X.plus (X.replace w)) * (r^n)^τ := by
  let n := Fintype.card C.leg
  let Y := X.replace (fun i => a^n * X.val i + b^n * w i)
  have H := z.operators ht hw C v (X.plus (X.replace w)) Y (fun _ => Operator.fold a b)
    (fun x => (Operator.fold_sum X w a b x).symm) (fun _ => r) (fun _ => hr) h
  simpa only [Finset.prod_const,Finset.card_univ] using H

theorem fold_infinite (v : NumberField.InfinitePlace K) (X : Raw C.leg K)
    (w : X.Index → K) (a b : K) :
    let n := Fintype.card C.leg
    z.val.val C (.inl v) (X.replace (fun i => a^n * X.val i + b^n * w i)) ≤
      z.val.val C (.inl v) (X.plus (X.replace w)) *
        ((Scaled.placesAbs (.inl v) a)^2 + (Scaled.placesAbs (.inl v) b)^2) ^ (n * (τ/2)) := by
  let r := (Scaled.placesAbs (.inl v) a)^2 + (Scaled.placesAbs (.inl v) b)^2
  have h := fold_bound z ht hw C (.inl v) X w a b (Real.sqrt_nonneg r)
    (fun _ => Operator.fold_infinite v a b)
  let n := Fintype.card C.leg
  have h' : ((Real.sqrt r)^n)^τ = r^(n * (τ/2)) := by
    rw [← Real.rpow_natCast_mul (Real.sqrt_nonneg r), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (show 0 ≤ r by unfold r; positivity)]
    congr 1
    ring
  exact h.trans_eq (congrArg _ h')

theorem fold_finite (v : NumberField.FinitePlace K) (X : Raw C.leg K) (w : X.Index → K) :
    z.val.val C (.inr v) (X.replace (X.val + w)) ≤ z.val.val C (.inr v) (X.plus (X.replace w)) := by
  have h := fold_bound z ht hw C (.inr v) X w 1 1 zero_le_one (fun _ => Operator.fold_finite v)
  simpa only [one_pow,one_mul,Real.one_rpow,mul_one,Pi.add_def] using h

end
end ZilberPink.Spectrum.Adelic.Evaluation

/-!
## Optimizing the weighted sum at an archimedean place

The weights available in the fold are positive rationals.
Approximation from above lets us use real weights whose squares
are the powers of the two values with exponent `(u+r)⁻¹`.
-/

namespace ZilberPink.Spectrum.Adelic
open Filter
open scoped Topology

theorem fold_optimum {u r X Y H : ℝ} (hu : 0 < u) (hr : 0 ≤ r)
    (hX : 0 < X) (hY : 0 < Y) (hH : 0 ≤ H)
    (h : ∀ a b : ℚ, 0 < a → 0 < b →
      H ≤ ((a:ℝ)^2 + (b:ℝ)^2)^r *
        ((X / (a:ℝ)^(2*r))^u⁻¹ + (Y / (b:ℝ)^(2*r))^u⁻¹)^u) :
    H^(u+r)⁻¹ ≤ X^(u+r)⁻¹ + Y^(u+r)⁻¹ := by
  have hreal (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      H ≤ (a^2 + b^2)^r * ((X / a^(2*r))^u⁻¹ + (Y / b^(2*r))^u⁻¹)^u := by
    obtain ⟨v,_,hv,tv⟩ := Real.exists_seq_rat_strictAnti_tendsto a
    obtain ⟨w,_,hw,tw⟩ := Real.exists_seq_rat_strictAnti_tendsto b
    have term (Z c : ℝ) (hc : 0 < c) (s : ℕ → ℚ) (ts : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 c)) :
        Tendsto (fun n => (Z / (s n : ℝ)^(2*r))^u⁻¹) atTop (𝓝 ((Z / c^(2*r))^u⁻¹)) :=
      (tendsto_const_nhds.div (ts.rpow_const (.inl hc.ne'))
        (Real.rpow_pos_of_pos hc _).ne').rpow_const (.inr (inv_nonneg.mpr hu.le))
    have hl := (((tv.pow 2).add (tw.pow 2)).rpow_const (.inr hr)).mul
      (((term X a ha v tv).add (term Y b hb w tw)).rpow_const (.inr hu.le))
    exact ge_of_tendsto' hl fun n =>
      h _ _ (Rat.cast_pos.mp (ha.trans (hv n))) (Rat.cast_pos.mp (hb.trans (hw n)))
  have hp := add_pos_of_pos_of_nonneg hu hr
  let q (Z : ℝ) := Z^(u+r)⁻¹
  have hq (Z : ℝ) (hZ : 0 < Z) : 0 < q Z := Real.rpow_pos_of_pos hZ _
  have he (Z : ℝ) (hZ : 0 < Z) : (Z / (Real.sqrt (q Z))^(2*r))^u⁻¹ = q Z := by
    have hx := hq Z hZ
    rw [Real.rpow_mul (Real.sqrt_nonneg _),Real.rpow_two,Real.sq_sqrt hx.le]
    have hd : Z / (q Z)^r = (q Z)^u := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hx _).ne',← Real.rpow_add hx]
      exact (Real.rpow_inv_rpow hZ.le hp.ne').symm
    rw [hd,Real.rpow_rpow_inv hx.le hu.ne']
  have hx := hq X hX
  have hy := hq Y hY
  have hg := hreal _ _ (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hy)
  rw [Real.sq_sqrt hx.le,Real.sq_sqrt hy.le,he X hX,he Y hY,← Real.rpow_add (add_pos hx hy),
    add_comm r u] at hg
  exact (Real.rpow_le_rpow hH hg (inv_nonneg.mpr hp.le)).trans_eq
    (Real.rpow_rpow_inv (add_pos hx hy).le hp.ne')

/-- Approximation from above also allows either summand to vanish. -/
theorem fold_optimum_nonneg {u r X Y H : ℝ} (hu : 0 < u) (hr : 0 ≤ r)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hH : 0 ≤ H)
    (h : ∀ a b : ℚ, 0 < a → 0 < b →
      H ≤ ((a:ℝ)^2 + (b:ℝ)^2)^r *
        ((X / (a:ℝ)^(2*r))^u⁻¹ + (Y / (b:ℝ)^(2*r))^u⁻¹)^u) :
    H^(u+r)⁻¹ ≤ X^(u+r)⁻¹ + Y^(u+r)⁻¹ := by
  obtain ⟨v,_,hv,tv⟩ := Real.exists_seq_rat_strictAnti_tendsto X
  obtain ⟨w,_,hw,tw⟩ := Real.exists_seq_rat_strictAnti_tendsto Y
  have hp := inv_nonneg.mpr (add_nonneg hu.le hr)
  refine ge_of_tendsto' ((tv.rpow_const (.inr hp)).add (tw.rpow_const (.inr hp))) fun n => ?_
  refine fold_optimum hu hr (hX.trans_lt (hv n)) (hY.trans_lt (hw n)) hH fun a b ha hb => ?_
  refine (h a b ha hb).trans ?_
  gcongr
  · exact (hv n).le
  · exact (hw n).le

end ZilberPink.Spectrum.Adelic

/-!
## The ordinary sum at infinity

The direct sum is tagged at every leg. Fold the two blocks
with weights a and b, compensating on the summands for the
product of the weights across all legs. Positive rational
weights suffice to optimize the bound.
-/

namespace ZilberPink.Spectrum.Adelic
noncomputable section
open Tensor Local
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
  {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
  (z : Evaluation F τ) (ht : 0 < τ) (hw : ∀ D, 0 ≤ W D) (C : Config ℂ)

/-- The soft sum parameter in §A9 of OpenAI, *Adelic comparison
for tensors and Hodge filtrations*. -/
def sumWidth (W : Config ℂ → ℝ) (τ : ℝ) (C : Config ℂ) :=
  W C + τ/2 + (Fintype.card C.leg:ℝ) * (τ/2)

theorem sumWidth_ge (ht : 0 ≤ τ) : W C + τ ≤ sumWidth W τ C := by
  have h : (1:ℝ) ≤ Fintype.card C.leg := by exact_mod_cast Fintype.card_pos (α:=C.leg)
  unfold sumWidth
  linarith only [mul_le_mul_of_nonneg_right h ht]

namespace Evaluation
variable (v : NumberField.InfinitePlace K)

private theorem rat_value (a : ℚ) (ha : 0 < a) :
    Scaled.placesAbs (.inl v) (a:K) = (a:ℝ) := by
  rw [← Scaled.placesNorm_a (ι:=Bool)]
  change ‖v.embedding (a:K)‖ = (a:ℝ)
  rw [map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by exact_mod_cast ha)]

include ht in
private theorem scaled_price (T : Raw C.leg K) (a : ℚ) (ha : 0 < a) (n : ℕ) :
    z.val.val C (.inl v) (T.replace (fun i => ((a:K)^n)⁻¹ * T.val i)) =
      z.val.val C (.inl v) T / (a:ℝ)^(2*((n:ℝ)*(τ/2))) := by
  have he := z.scale ht C (.inl v) T ((a:K)^n)⁻¹
  unfold Raw.replace
  rw [he, map_inv₀, map_pow, rat_value v a ha,
    Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by positivity)]
  rw [show 2*((n:ℝ)*(τ/2)) = (n:ℝ)*τ by ring,div_eq_mul_inv,mul_comm]

include ht hw in
private theorem tagged (X Y : Raw C.leg K) :
    z.price C (.inl v) (X.plus Y) =
      (z.price C (.inl v) X ^ (W C+τ/2)⁻¹ + z.price C (.inl v) Y ^ (W C+τ/2)⁻¹)^(W C+τ/2) := by
  have hp : 0 < W C + τ/2 := add_pos_of_nonneg_of_pos (hw C) (half_pos ht)
  have h := z.direct_full ht C (.inl v) hw X Y
  simp only [Parity.overhead, hp.ne', if_false] at h
  have he := congrArg (fun x : ℝ => x ^ (W C+τ/2)) h
  exact (Real.rpow_inv_rpow (z.nonneg C (.inl v) (X.plus Y)) hp.ne').symm.trans he

include ht hw in
theorem arch_sum (T : Raw C.leg K) (x y : T.Index → K) :
    z.price C (.inl v) (T.replace (x+y)) ^ (sumWidth W τ C)⁻¹ ≤
      z.price C (.inl v) (T.replace x) ^ (sumWidth W τ C)⁻¹ +
      z.price C (.inl v) (T.replace y) ^ (sumWidth W τ C)⁻¹ := by
  let n := Fintype.card C.leg
  let r := (n:ℝ)*(τ/2)
  have hu : 0 < W C + τ/2 := add_pos_of_nonneg_of_pos (hw C) (half_pos ht)
  have hr : 0 ≤ r := mul_nonneg (Nat.cast_nonneg n) (half_pos ht).le
  refine fold_optimum_nonneg hu hr (z.nonneg C (.inl v) _) (z.nonneg C (.inl v) _)
    (z.nonneg C (.inl v) _) fun a b ha hb => ?_
  let t (w : T.Index → K) (c : ℚ) := T.replace (fun i => ((c:K)^n)⁻¹ * w i)
  have hs w c (hc : 0 < c) :
      z.price C (.inl v) (t w c) = z.price C (.inl v) (T.replace w) / (c:ℝ)^(2*r) :=
    scaled_price z ht C v (T.replace w) c hc n
  have h := z.fold_infinite ht hw C v (t x a) (t y b).val (a:K) (b:K)
  have he : ((t x a).replace (fun i => (a:K)^n * (t x a).val i + (b:K)^n * (t y b).val i)) =
      T.replace (x+y) := by
    have h₁ : (a:K)^n ≠ 0 := pow_ne_zero _ (by exact_mod_cast ha.ne')
    have h₂ : (b:K)^n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hb.ne')
    refine congrArg T.replace (funext fun i => ?_)
    exact congrArg₂ (· + ·) (mul_inv_cancel_left₀ h₁ _) (mul_inv_cancel_left₀ h₂ _)
  change z.price C (.inl v) _ ≤ z.price C (.inl v) ((t x a).plus (t y b)) * _ at h
  rw [he,rat_value v a ha,rat_value v b hb,tagged z ht hw,hs x a ha,hs y b hb,mul_comm] at h
  exact h

/-- A subadditive normalization depending only on this placement. -/
def archPrice : Price (LocalNorm.archimedean (ι:=C.leg) v.embedding) (τ/sumWidth W τ C) :=
  z.softened ht C (.inl v) (hw C) _ (sumWidth_ge C ht.le) (arch_sum z ht hw C v)

include ht hw in
/-- At a finite place the scale is the geometric width alone. -/
theorem finite_sum (w : NumberField.FinitePlace K) (T : Raw C.leg K) (x y : T.Index → K) :
    let P := z.price C (.inr w)
    if W C = 0 then P (T.replace (x+y)) ≤ max (P (T.replace x)) (P (T.replace y))
    else P (T.replace (x+y)) ^ (W C)⁻¹ ≤
      P (T.replace x) ^ (W C)⁻¹ + P (T.replace y) ^ (W C)⁻¹ := by
  have h := z.fold_finite ht hw C w (T.replace x) y
  have hd := z.direct_full ht C (.inr w) hw (T.replace x) (T.replace y)
  simp only [Parity.overhead,add_zero] at hd
  dsimp only
  by_cases he : W C = 0
  · rw [if_pos he] at hd ⊢
    exact h.trans_eq hd
  rw [if_neg he] at hd ⊢
  exact (Real.rpow_le_rpow (z.nonneg _ _ _) h (inv_nonneg.mpr (hw C))).trans_eq hd

end Evaluation

end
end ZilberPink.Spectrum.Adelic
