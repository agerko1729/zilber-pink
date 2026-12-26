import ZilberPink.Spectrum.Bridge.Phase
import ZilberPink.Spectrum.Bridge.Cost

/-!
# Normalization at the primes above two

The bridge uses the rational normalization only above two.
At every other finite place the phase has absolute value one.
-/

namespace ZilberPink.Spectrum.Phase
open NumberField Adelic Thermal
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K]

structure TwoWeights (K : Type*) [Field K] [NumberField K] [Scaling K] : Prop where
  weight : ∑ v ∈ above K Nat.prime_two, Scaled.weight (.inr v) = 1
  value : ∀ v ∈ above K Nat.prime_two, Scaled.finiteAbs v 2 = 1/2

theorem rational_two (K : Type*) [Field K] [NumberField K] : @TwoWeights K _ _ (Scaling.rational K) := by
  letI := Scaling.rational K
  refine ⟨Scaled.sum_weight_above K Nat.prime_two, fun v hv => ?_⟩
  have h := Scaled.rational_prime_abs v
  rw [(mem_above v _).mp hv] at h
  simpa only [Nat.cast_ofNat,one_div] using h

private theorem phase_unit (v : FinitePlace K) (hv : v ∉ above K Nat.prime_two) (a b c : Bit) :
    Scaled.finiteAbs v (phase a b c : K) = 1 := by
  have he : v (2:K) = 1 := by
    rw [above,Set.Finite.mem_toFinset] at hv
    exact not_ne_iff.mp hv
  have hu : Scaled.finiteAbs v 2 = 1 := by
    change v (2:K) ^ (Scaling.factor v)⁻¹ = 1
    rw [he,Real.one_rpow]
  have h := abs_phase a b c
  rcases (abs_eq (by norm_num : (0:ℚ) ≤ 1/2)).mp h with e | e <;>
    simp [e,hu]

theorem outside_two (C : Config ℂ) (w : FinitePlace K) (hw : w ∉ above K Nat.prime_two)
    (X : Raw C.leg K) (l r m : C.leg) (u : X.site l → Bit) (v : X.site r → Bit) :
    (Scaled.placesNorm (.inr w)).norm (attach X l r m u v) ≤ (Scaled.placesNorm (.inr w)).norm X := by
  let N := Scaled.placesNorm (ι:=C.leg) (.inr w)
  refine LocalNorm.maximum_le (Scaled.finiteAbs w) _ (N.nonneg X) fun y => ?_
  obtain ⟨⟨x,c⟩,rfl⟩ := (index X m).surjective y
  rw [attach_val,map_mul,phase_unit w hw,one_mul]
  exact N.entry_le X x

end
end ZilberPink.Spectrum.Phase

/-!
## Dyadic cost of attaching a midpoint bit

At a finite place, selecting entries locally cannot increase
the price even if some entries are repeated. Above two, the
denominator cancels the linear correction from the two sign
matrices, leaving the hyperbolic cosine term of §A10 of
OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum
noncomputable section
open NumberField Thermal Adelic
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (C : Config ℂ) (v : FinitePlace K)

include ht hw in
theorem Adelic.Evaluation.finite_select (A B : Raw C.leg K) (f : ∀ j, B.site j → A.site j)
    (he : ∀ x, B.val x = A.val (fun j => f j (x j))) :
    U.price C (.inr v) B ≤ U.price C (.inr v) A := by
  classical
  let M j y x : K := if x = f j y then 1 else 0
  have hm j : Operator.Bound (.inr v) (M j) 1 := by
    refine Operator.bound_integral v _ fun y x => ?_
    unfold M
    split <;> simp
  have h (y : B.Index) : B.val y = ∑ x, (∏ j, M j (y j) (x j)) * A.val x :=
    (he y).trans (A.eval_delta _).symm
  simpa only [Finset.prod_const_one,Real.one_rpow,mul_one] using
    U.operators ht hw C (.inr v) A B M h (fun _ => 1) (fun _ => zero_le_one) hm

namespace Phase
variable (hv : Scaled.finiteAbs v 2 = 1/2) (g : ℝ) (hg : 0 < g)
include ht hw hd hv hg

private theorem wire_price (l m : C.leg) (hl : dist (C.point m) (C.point l) = g/2) :
    U.price C (.inr v) (wire l m) = Real.exp (soft g τ) := by
  let D := Config.pair (C.point m) (C.point l)
  let f (b : Bool) := if b then l else m
  have he : D.point = C.point ∘ f := funext fun b => by cases b <;> rfl
  have hp : U.price D (.inr v) (Signal.Sign K) = U.price C (.inr v) (wire l m) :=
    U.place ht (D:=D) (C:=C) f he (.inr v) (Signal.Sign K)
  rw [← hp, ← Signal.dyadic_sign U ht hw hd _ _ g hg hl v hv,
    Real.exp_log (Signal.sign_pos U ht _ _ _)]

variable (l r m : C.leg) (hl : dist (C.point l) (C.point m) = g/2)
    (hr : dist (C.point m) (C.point r) = g/2)
include hl hr

theorem dyadic_selection (X Y : Raw C.leg K)
    (h : let T := (X.times (wire l m)).times (wire r m)
      ∃ f : ∀ j, Y.site j → T.site j, ∀ x, 2 * Y.val x = T.val (fun j => f j (x j))) :
    U.price C (.inr v) Y ≤ U.price C (.inr v) X *
      Real.exp (g * Real.log 2 + g * Real.log (Real.cosh (τ * Real.log 2 / g))) := by
  obtain ⟨f,hf⟩ := h
  let P := U.price C (.inr v)
  let Z := Y.replace fun x => 2 * Y.val x
  have hs : P Z = (1/2 : ℝ)^τ * P Y := by
    rw [← hv]
    exact U.scale ht C (.inr v) Y 2
  have hm (A B : Raw C.leg K) : P (A.times B) = P A * P B := U.times ht C (.inr v) A B
  have ha : P (wire l m) = _ := wire_price U ht hw hd C v hv g hg l m ((dist_comm _ _).trans hl)
  have hb : P (wire r m) = _ := wire_price U ht hw hd C v hv g hg r m hr
  have hh : P Z ≤ P ((X.times (wire l m)).times (wire r m)) :=
    U.finite_select ht hw C v _ _ f hf
  rw [hs,hm,hm,ha,hb,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 1/2),
    one_div,Real.log_inv,neg_mul,mul_comm (Real.log 2),Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _)] at hh
  rw [← soft_value g τ hg, two_mul, Real.exp_add, Real.exp_add]
  exact hh.trans_eq (by ring)

theorem dyadic_attach (X : Raw C.leg K) (u : X.site l → Bit) (w : X.site r → Bit)
    (hx : ∃ x, X.val x ≠ 0) :
    Real.log (U.price C (.inr v) (attach X l r m u w)) ≤ Real.log (U.price C (.inr v) X) +
      (g * Real.log 2 + g * Real.log (Real.cosh (τ * Real.log 2 / g))) := by
  have h := dyadic_selection U ht hw hd C v hv g hg l r m hl hr X (attach X l r m u w)
    (selection X l r m u w)
  have hp (A : Raw C.leg K) (ha : ∃ x, A.val x ≠ 0) : 0 < U.price C (.inr v) A := by
    obtain ⟨x,hx⟩ := ha
    exact (Real.rpow_pos_of_pos ((Scaled.placesNorm _).a.pos hx) _).trans_le
      ((U.val.property C (.inr v) A).2.2 x)
  have hh := Real.log_le_log (hp _ (attach_nonzero X l r m u w hx)) h
  rwa [Real.log_mul (hp X hx).ne' (Real.exp_ne_zero _),Real.log_exp] at hh

end Phase
end
end ZilberPink.Spectrum

/-!
## Geometric cost of a shared bit

Joining each endpoint to the middle leg pays for the shared
label in the recovery of §A10 of OpenAI, *Adelic comparison
for tensors and Hodge filtrations*. When the middle point lies
on a geodesic, the two lengths sum to the endpoint distance.
-/

namespace ZilberPink.Spectrum.Phase
open Tensor
noncomputable section
variable {K Z : Type*} [Field K] [NumberField K] [PseudoMetricSpace Z]
  {W : Config Z → ℝ} {mode : OrderKind} (F : SpectralFamily K mode W)
  (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
  (C : Config Z) (l r m : C.leg)
include hw hd

theorem shared_width :
    W C * width (F.eval C) {l,m,r} ≤ dist (C.point l) (C.point m) + dist (C.point m) (C.point r) := by
  have hf : MonotoneMap (· ≤ ·) (F.eval C) := fun _ _ h => F.mono C _ _ (mode.of_le h)
  have h := mul_le_mul_of_nonneg_left (width_insert (F.eval C) hf {m,r} m l (by simp)) (hw C)
  rw [width_pair, mul_add, ← F.pair_width, ← F.pair_width, hd, hd, dist_comm (C.point m) (C.point l),
    add_comm] at h
  exact h

open private log_mul_le from ZilberPink.Spectrum.Transport in
theorem recovered_price {X Y : Raw C.leg K} {g : ℝ}
    (hg : dist (C.point l) (C.point m) + dist (C.point m) (C.point r) ≤ g)
    (h : Y.Restr (X.times (Raw.shared {l,m,r}))) :
    F.prices C (ofRaw Y) ≤ F.prices C (ofRaw X) + g * Real.log 2 := by
  have hf : MonotoneMap (· ≤ ·) (F.eval C) := fun _ _ he => F.mono C _ _ (mode.of_le he)
  have hl := (log_mono (F.eval C) hf (restricts.mpr h)).trans
    (log_mul_le (F.eval C) hf (ofRaw X) (ofRaw (Raw.shared {l,m,r})))
  have hs := (shared_width F hw hd C l r m).trans hg
  rw [width, ← mul_div_assoc, div_le_iff₀ (Real.log_pos one_lt_two)] at hs
  exact (mul_le_mul_of_nonneg_left hl (hw C)).trans ((mul_add _ _ _).le.trans (add_le_add le_rfl hs))

end
end ZilberPink.Spectrum.Phase

/-!
## Recovering exchanged bit indices

In §A10 of OpenAI, *Adelic comparison for tensors and
Hodge filtrations*, a shared bit guesses the parity of the
retained bits. The sum over the midpoint index cancels the
wrong guess. This leaves a local pullback at the correct
parity, allowing the endpoint alphabets to carry other data.
-/

namespace ZilberPink.Spectrum.Phase
open Thermal
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

open private Raw.eval_left from ZilberPink.Spectrum.Restriction in
private theorem select_shared (A Y : Raw ι K) (S : Finset ι)
    (M : ∀ i, Bit → Y.site i → A.site i → K)
    (h : ∀ y, Y.val y = ∑ t, A.eval (fun i => M i (Raw.label S t i) (y i))) :
    Y.Restr (A.times (Raw.shared S)) := by
  refine ⟨fun i y z => M i z.2 y z.1, fun y => ?_⟩
  change Y.val y = (A.times (Raw.shared S)).eval (fun i z => M i z.2 (y i) z.1)
  rw [h, Raw.eval_left]
  simp_rw [Raw.eval_shared, Finset.mul_sum]
  unfold Raw.eval
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable [CharZero K]

private theorem checksum (a b t : Bit) :
    ∑ c, (sign c t : K) * (phase a b c : K) = if t = a+b then 1 else 0 := by
  have h := congrArg (fun x : ℚ => (x : K)) (Thermal.recover a b t)
  simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, apply_ite, Rat.cast_one, Rat.cast_zero,
    mul_comm] using h

variable (X : Raw ι K) (l r m : ι) (u : X.site l → Bit) (v : X.site r → Bit)

/-- Only the endpoints need access to the guess when
choosing entries. The middle site uses it in the sign. -/
theorem recover (Y : Raw ι K) (f : ∀ i, Bit → Y.site i → X.site i) (s : Y.Index → Bit)
    (hf : ∀ i, i ≠ l → i ≠ r → ∀ t y, f i t y = f i 0 y)
    (hs : ∀ y t, u (f l t (y l)) + v (f r t (y r)) = s y)
    (he : ∀ y, Y.val y = X.val (fun i => f i (s y) (y i))) :
    Y.Restr ((attach X l r m u v).times (Raw.shared {l,m,r})) := by
  classical
  let S : Finset ι := {l,m,r}
  let A := attach X l r m u v
  let M : ∀ i, Bit → Y.site i → A.site i → K := fun i t y z =>
    (if z.1 = f i t y then 1 else 0) * (if h : m = i then (sign (z.2 ⟨(),h⟩) t : K) else 1)
  refine select_shared A Y S M fun y => ?_
  let a (t : Bit) : X.Index := fun i => f i t (y i)
  have hh (i : ι) (t : Bit) : f i (Raw.label S t i) (y i) = a t i := by
    by_cases h : i ∈ S
    · exact congrArg (fun z => f i z (y i)) (if_pos h)
    rw [Raw.label, if_neg h]
    exact (hf i (fun e => h (by simp [S,e])) (fun e => h (by simp [S,e])) t _).symm
  let e : X.Index × Bit ≃ A.Index := index X m
  have hp (x : X.Index) (c t : Bit) :
      (∏ i, M i (Raw.label S t i) (y i) (e (x,c) i)) =
        (if x = a t then 1 else 0) * (sign c t : K) := by
    change (∏ i, (if x i = f i (Raw.label S t i) (y i) then 1 else 0) *
      (if m = i then (sign c (Raw.label S t i) : K) else 1)) = _
    simp only [hh, Finset.prod_mul_distrib, Fintype.prod_boole, ← funext_iff]
    rw [Fintype.prod_eq_single m (fun i hi => if_neg hi.symm)]
    simp only [↓reduceIte, Raw.label, if_pos (show m ∈ S by simp [S])]
  have ht (t : Bit) : A.eval (fun i => M i (Raw.label S t i) (y i)) =
      if t = s y then X.val (a t) else 0 := by
    rw [Raw.eval, ← e.sum_comp, Fintype.sum_prod_type]
    simp_rw [hp]
    rw [Fintype.sum_eq_single (a t)]
    · simp only [↓reduceIte, one_mul]
      change (∑ c, (sign c t : K) * ((phase (u (a t l)) (v (a t r)) c : K) * X.val (a t))) = _
      simp only [← mul_assoc, ← Finset.sum_mul, checksum, a, hs, ite_mul, one_mul, zero_mul]
    intro x hx
    simp only [if_neg hx, zero_mul, Finset.sum_const_zero]
  simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact he y

end
end ZilberPink.Spectrum.Phase

/-!
## Interchanging positions of two binary legs

For whole bit alphabets the recovered array is the input
grouped along the transposition. Compatibility then gives
a bound at the transposed placement of the original tensor.
-/

namespace ZilberPink.Spectrum.Phase
open Thermal Tensor
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

private theorem add_both (a b t : Bit) : a+t+(b+t) = a+b := by
  fin_cases a <;> fin_cases b <;> fin_cases t <;> decide

theorem recover_swap [CharZero K] (X : Raw ι K) (l r m : ι)
    (u : X.site l ≃ Bit) (v : X.site r ≃ Bit) (hlr : l ≠ r) :
    (Raw.merge (Equiv.swap l r) X).Restr ((attach X l r m u v).times (Raw.shared {l,m,r})) := by
  let σ := Equiv.swap l r
  let Y := Raw.merge σ X
  let a (y : Y.site l) := v (y ⟨r, Equiv.swap_apply_right l r⟩)
  let b (y : Y.site r) := u (y ⟨l, Equiv.swap_apply_left l r⟩)
  let L (t : Bit) (y : Y.site l) := u.symm (a y + t)
  let R (t : Bit) (y : Y.site r) := v.symm (b y + t)
  let f (i : ι) : Bit → Y.site i → X.site i :=
    if h : i = l then h.symm ▸ L else if k : i = r then k.symm ▸ R
    else fun _ y => y ⟨i, Equiv.swap_apply_of_ne_of_ne h k⟩
  have hL : f l = L := by simp [f]
  have hR : f r = R := by simp [f,hlr.symm]
  let s (y : Y.Index) := a (y l) + b (y r)
  refine recover X l r m u v Y f s (fun _ h k _ _ => by simp [f,h,k]) ?_ ?_
  · intro y t
    simp only [hL,hR,L,R,Equiv.apply_symm_apply,add_both,s]
  intro y
  change X.val (Raw.mergeIndex σ X y) = _
  apply congrArg X.val
  funext i
  by_cases h : i = l
  · subst i
    rw [hL, Raw.mergeIndex_at σ X y ⟨l, Equiv.swap_apply_left l r⟩]
    simp only [s, L, (swap_indices (a (y l)) (b (y r))).1, b, Equiv.symm_apply_apply]
  by_cases k : i = r
  · subst i
    rw [hR, Raw.mergeIndex_at σ X y ⟨r, Equiv.swap_apply_right l r⟩]
    simp only [s, R, (swap_indices (a (y l)) (b (y r))).2, a, Equiv.symm_apply_apply]
  simp only [f, dif_neg h, dif_neg k]
  exact Raw.mergeIndex_at σ X y ⟨i, Equiv.swap_apply_of_ne_of_ne h k⟩

variable [NumberField K] [Nontrivial ι] {Z : Type*} [PseudoMetricSpace Z]
  {W : Config Z → ℝ} {mode : OrderKind} (F : SpectralFamily K mode W)
  (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)

include hw hd in
theorem swap_price (p : ι → Z) (X : Raw ι K) (l r m : ι)
    (u : X.site l ≃ Bit) (v : X.site r ≃ Bit) (hlr : l ≠ r) {g : ℝ}
    (hg : dist (p l) (p m) + dist (p m) (p r) ≤ g) :
    F.prices (Config.of (p ∘ Equiv.swap l r)) (ofRaw X) ≤
      F.prices (Config.of p) (ofRaw (attach X l r m u v)) + g * Real.log 2 := by
  have h := F.compatible (Config.of (p ∘ Equiv.swap l r)) (Config.of p) (Equiv.swap l r) rfl (ofRaw X)
  rw [place_mk] at h
  exact h.le.trans (recovered_price F hw hd (Config.of p) l r m hg (recover_swap X l r m u v hlr))

end
end ZilberPink.Spectrum.Phase
