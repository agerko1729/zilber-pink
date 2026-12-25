import ZilberPink.Spectrum.Extension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import ZilberPink.Spectrum.Wires

/-!
# Interpolating two spectral values

Joint evaluation on the prescribed family and on the two additional
elements has compact image. It therefore suffices to realize the
desired values at parameters with a common positive denominator.
-/

namespace ZilberPink.Spectrum
open Set
variable {S I : Type*} [CommSemiring S] {R : S → S → Prop}

private theorem closed_ratios {F : Set ℝ} (hF : IsClosed F)
    (hr : ∀ k n : ℕ, 0 < n → k ≤ n → (k : ℝ) / n ∈ F) : Icc 0 1 ⊆ F := by
  intro x hx
  rw [← hF.closure_eq]
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hp : 0 < (n : ℝ) := (one_div_pos.mpr hε).trans hn
  let k := ⌊x * n⌋₊
  have hx' := mul_nonneg hx.1 hp.le
  have hk : k ≤ n := Nat.cast_le.mp
    ((Nat.floor_le hx').trans (mul_le_of_le_one_left hp.le hx.2))
  refine ⟨(k : ℝ) / n, hr k n (Nat.cast_pos.mp hp) hk, ?_⟩
  rw [Real.dist_eq, show x - k / (n : ℝ) = (x * n - k) / n by
    rw [sub_div, mul_div_cancel_right₀ _ hp.ne'], abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  exact (Nat.abs_sub_floor_le hx').trans_lt (by simpa [mul_comm] using (div_lt_iff₀ hε).mp hn)

private theorem power_value {z β : ℝ} (hz : 0 < z) (hβ : 0 < β)
    {k n : ℕ} (hn : 0 < n) (he : z ^ n = β ^ k) : z = β ^ ((k : ℝ) / n) := by
  apply Real.log_injOn_pos hz (Real.rpow_pos_of_pos hβ _)
  rw [Real.log_rpow hβ, div_mul_eq_mul_div, eq_div_iff (Nat.cast_ne_zero.mpr hn.ne')]
  rw [mul_comm, ← Real.log_pow, he, Real.log_pow]

/-- Extend rational splits of the two logarithms to every real split,
retaining the prescribed values on a possibly infinite family. -/
theorem Bounded.interval_extension (h : Bounded R) {u v : S} (hu : R 1 u) (hv : R 1 v)
    (w : I → S) (y : I → ℝ) {β : ℝ} (hβ : 0 < β)
    (ht : ∀ t : ℕ × ℕ, 0 < t.1 + t.2 → ∃ g : S →+* ℝ, MonotoneMap R g ∧
      (∀ i, g (w i) = y i) ∧ g u ^ (t.1 + t.2) = β ^ t.1 ∧ g v ^ (t.1 + t.2) = β ^ t.2)
    {a : ℝ} (ha : a ∈ Icc 0 1) :
    ∃ g : S →+* ℝ, MonotoneMap R g ∧ (∀ i, g (w i) = y i) ∧
      Real.log (g u) = a * Real.log β ∧ Real.log (g v) = (1 - a) * Real.log β := by
  let E (f : S → ℝ) := (f ∘ w, f u, f v)
  let L (x : ℝ) := (y, β ^ x, β ^ (1 - x))
  have hE : Continuous E := (continuous_pi fun i => continuous_apply (w i)).prodMk
    ((continuous_apply u).prodMk (continuous_apply v))
  have hpow := Real.continuous_const_rpow hβ.ne'
  have hL : Continuous L := continuous_const.prodMk
    (hpow.prodMk (hpow.comp (continuous_const.sub continuous_id)))
  have hc := (h.compact_spectrum.image hE).isClosed.preimage hL
  have hr (k n : ℕ) (hn : 0 < n) (hk : k ≤ n) : (k : ℝ) / n ∈ L ⁻¹' (E '' spectrum R) := by
    have he : k + (n - k) = n := by omega
    obtain ⟨g, hg, hw, h₁, h₂⟩ := ht (k, n-k) (by simpa [he] using hn)
    simp only [he] at h₁ h₂
    have hp (z : S) (hz : R 1 z) : 0 < g z :=
      zero_lt_one.trans_le (by simpa using hg _ _ hz)
    refine ⟨g, ⟨g, hg, rfl⟩, Prod.ext (funext hw) (Prod.ext ?_ ?_)⟩
    · exact power_value (hp u hu) hβ hn h₁
    change g v = β ^ (1 - (k : ℝ) / n)
    rw [power_value (hp v hv) hβ hn h₂, Nat.cast_sub hk, sub_div, div_self (Nat.cast_ne_zero.mpr hn.ne')]
  obtain ⟨_, ⟨g, hg, rfl⟩, he⟩ := closed_ratios hc hr ha
  have hu' : g u = β ^ a := congrArg (fun z => z.2.1) he
  have hv' : g v = β ^ (1 - a) := congrArg (fun z => z.2.2) he
  exact ⟨g, hg, fun i => congrArg (fun z => z.1 i) he,
    by rw [hu', Real.log_rpow hβ], by rw [hv', Real.log_rpow hβ]⟩

end ZilberPink.Spectrum

/-!
## Balancing two wires at an extra site

For weights a, b, group each incident wire into batches of a+b.
On the old sites replace each left batch by a copies of the
original wire and each right batch by b copies. A common
multiplier balances the two bundles in a chosen monomial.
-/

namespace ZilberPink.Spectrum.Tensor
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
local notation "T" => Tensor ι K
local notation "U" => Tensor (Option ι) K

/-- The paired evaluations of one formal product. -/
def Paired (p q : ι) (t : ℕ × ℕ) (x : U) (y : T) : Prop :=
  ∃ (z : T) (a b : ℕ), x = pad z * (wire none (some p)^(t.1+t.2))^a * (wire none (some q)^(t.1+t.2))^b ∧
    y = z * wire p q^(t.1*a+t.2*b)

variable {p q : ι} {t : ℕ × ℕ} {x x' : Tensor (Option ι) K} {y y' : Tensor ι K}

theorem Paired.padded (z : T) : Paired p q t (pad z) z := ⟨z, 0, 0, by simp, by simp⟩

theorem Paired.one : Paired p q t (1 : U) 1 := by simpa [pad_one] using padded (t := t) (p := p) (q := q) (1:T)

theorem Paired.mul (h : Paired p q t x y) (k : Paired p q t x' y') : Paired p q t (x*x') (y*y') := by
  obtain ⟨z, a, b, rfl, rfl⟩ := h
  obtain ⟨w, c, d, rfl, rfl⟩ := k
  refine ⟨z*w, a+c, b+d, ?_, ?_⟩
  · rw [pad_mul, pow_add _ a c, pow_add _ b d]; ac_rfl
  simp only [mul_add, pow_add]
  ac_rfl

theorem Paired.pow (h : Paired p q t x y) (n : ℕ) : Paired p q t (x^n) (y^n) := by
  induction n with
  | zero => simpa using (one (K := K) (t := t) (p := p) (q := q))
  | succ n ih => simpa [pow_succ] using ih.mul h

theorem Paired.balance [Nonempty ι] (h : Paired p q t x y) (hp : p ≠ q) :
    ∃ (u : U) (v : T), Paired p q t u v ∧ 1 ≤ v ∧ Hits (x*u) (y*v) := by
  obtain ⟨z, a, b, rfl, rfl⟩ := h
  refine ⟨(wire none (some p)^(t.1+t.2))^b * (wire none (some q)^(t.1+t.2))^a, wire p q^(t.1*b+t.2*a),
    ⟨1, b, a, by simp [pad_one], by simp⟩, ?_, ?_⟩
  · simpa using bounded.pow (one_le_wire (K := K) p q) (t.1*b+t.2*a)
  convert Hits.balanced hp z t (a+b) using 1 <;> simp only [mul_add, pow_add] <;> ac_rfl

/-- Sums of paired products. Upper bounds hold for every contraction. -/
inductive PairedSum (p q : ι) (t : ℕ × ℕ) : U → T → Prop
  | single {x : U} {y : T} : Paired p q t x y → PairedSum p q t x y
  | add {x x' : U} {y y' : T} : PairedSum p q t x y → PairedSum p q t x' y' → PairedSum p q t (x+x') (y+y')

theorem PairedSum.covers [Nonempty ι] (h : PairedSum p q t x y) (hp : p ≠ q) : Covers x y := by
  induction h with
  | single h =>
    obtain ⟨z, a, b, rfl, rfl⟩ := h
    exact Covers.monomial hp z t a b
  | add _ _ ih ik => exact ih.add ik

theorem PairedSum.mul (h : PairedSum p q t x y) (k : PairedSum p q t x' y') :
    PairedSum p q t (x*x') (y*y') := by
  induction h with
  | single h =>
    induction k with
    | single k => exact .single (h.mul k)
    | add _ _ ih ik => simpa [mul_add] using ih.add ik
  | add _ _ ih ik => simpa [add_mul] using ih.add ik

theorem PairedSum.pow (h : PairedSum p q t x y) (n : ℕ) : PairedSum p q t (x^n) (y^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact .single Paired.one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem PairedSum.zero : PairedSum p q t (0:U) 0 :=
  .single ⟨0, 0, 0, by simp [pad_zero], by simp⟩

theorem PairedSum.copies (h : PairedSum p q t x y) (n : ℕ) : PairedSum p q t ((n:U)*x) ((n:T)*y) := by
  induction n with
  | zero => simpa using (zero (K := K) (t := t) (p := p) (q := q))
  | succ n ih => simpa [Nat.cast_add, add_mul] using ih.add h

theorem Hits.copies [Nonempty ι] (h : Hits x y) (n : ℕ) : Hits ((n:U)*x) ((n:T)*y) := by
  induction n with
  | zero => simpa using (zero (ι := ι) (K := K))
  | succ n ih => simpa [Nat.cast_add, add_mul] using ih.add h

variable {I : Type*} {w : I → Tensor (Option ι) K} {v : I → Tensor ι K}

theorem pair_monomial (h : ∀ i, Paired p q t (w i) (v i)) (s : Multiset I) :
    Paired p q t (monomial w s) (monomial v s) := by
  induction s using Multiset.induction_on with
  | empty => simpa [monomial] using (Paired.one (t := t) (p := p) (q := q) (K := K))
  | cons i s ih => simpa [monomial] using (h i).mul ih

theorem pair_polynomial (h : ∀ i, Paired p q t (w i) (v i)) (s : Multiset (Multiset I)) :
    PairedSum p q t (polynomial w s) (polynomial v s) := by
  induction s using Multiset.induction_on with
  | empty => simpa using (PairedSum.zero (t := t) (p := p) (q := q) (K := K))
  | cons i s ih => simpa [polynomial] using (PairedSum.single (pair_monomial h i)).add ih

end
end ZilberPink.Spectrum.Tensor

/-!
## Comparing paired wire products

The relation on the added site need only descend in the case
of a lower bound witnessed by one contraction and an upper
bound holding on every contraction at every power.
-/

namespace ZilberPink.Spectrum.Tensor
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
local notation "T" => Tensor ι K
local notation "U" => Tensor (Option ι) K

def Descends (R : U → U → Prop) (S : T → T → Prop) : Prop :=
  ∀ {x y a b}, Hits x a → (∀ n : ℕ, Covers (y^n) (b^n)) → R x y → S a b

theorem descends_exact : Descends (K := K) (ι := ι) (· ≤ ·) (· ≤ ·) := by
  intro x y a b h k l
  have h' : Covers y b := by simpa using k 1
  exact h' _ (h.mono l)

variable [Nonempty ι] {p q : ι} {t : ℕ × ℕ} {R : Tensor (Option ι) K → Tensor (Option ι) K → Prop}
  {S : Tensor ι K → Tensor ι K → Prop}
  {f : Tensor ι K →+* ℝ}

private theorem compare_paired (h : Descends (ι := ι) (K := K) R S) (hr : Bounded R)
    (hf : MonotoneMap S f) (hm : MonotoneMap (· ≤ ·) f) (hp : p ≠ q)
    {x y : U} {a b : T} (hx : Paired p q t x a) (hy : PairedSum p q t y b) (c : ℕ)
    (l : R ((c:U)*x) y) : (c:ℝ)*f a ≤ f b := by
  obtain ⟨u, v, hp', hv, ha⟩ := hx.balance hp
  have hu : 0 < f v := zero_lt_one.trans_le (by simpa using hm _ _ hv)
  have hb := hy.mul (.single hp')
  have hl : R ((c:U)*(x*u)) (y*u) := by simpa only [mul_assoc] using hr.mul l u
  have hs := hf _ _ (h (ha.copies c) (fun n => (hb.pow n).covers hp) hl)
  simp only [map_mul, map_natCast, ← mul_assoc] at hs
  exact le_of_mul_le_mul_right hs hu

theorem realize_paired (h : Descends (ι := ι) (K := K) R S) (hr : Bounded R) (hf : MonotoneMap S f)
    (hm : MonotoneMap (· ≤ ·) f) (hp : p ≠ q) {I : Type*} (w : I → U) (v : I → T)
    (hx : ∀ i, Paired p q t (w i) (v i)) (hv : ∀ i, 1 ≤ v i) :
    ∃ g : U →+* ℝ, MonotoneMap R g ∧ ∀ i, g (w i) = f (v i) := by
  have hpos {x : T} (h₁ : 1 ≤ x) : 0 < f x := zero_lt_one.trans_le (by simpa using hm _ _ h₁)
  have hw (i : I) : w i ≠ 0 := by
    intro hi
    have hl := compare_paired h hr hf hm hp (hx i) PairedSum.zero 1 (by simp [hi, hr.refl])
    exact (hpos (hv i)).not_ge (by simpa using hl)
  by_contra ht
  obtain ⟨P, c, s, _, hs, hl, hg⟩ := hr.separate_positive w hw (f ∘ v) (fun i => hpos (hv i)) ht
  obtain ⟨C, hC⟩ := hr.power_bound (a := (c:U) * monomial w s)
    (hr.one_polynomial (fun i => hr.one (hw i)) hs) (fun g hk => by
      simpa only [map_mul, map_natCast, map_monomial, map_polynomial] using hg g hk)
  rw [← map_monomial, ← map_polynomial] at hl
  have hb := hpos (bounded.one_polynomial hv hs)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C:ℝ) ((one_lt_div hb).mpr hl)
  have hh := hC n
  rw [mul_pow, ← Nat.cast_pow] at hh
  have hc := compare_paired h hr hf hm hp ((pair_monomial hx s).pow n)
    (((pair_polynomial hx P).pow n).copies C) (c^n) hh
  rw [map_mul, map_natCast, map_pow, map_pow, Nat.cast_pow, ← mul_pow] at hc
  rw [div_pow, lt_div_iff₀ (pow_pos hb n)] at hn
  exact hn.not_ge hc

end
end ZilberPink.Spectrum.Tensor

/-!
## Inserting a midpoint into the finite tensor spectrum

Preserve all values on tensors with a trivial new leg. The two
incident wires have the square root of the value of the old
wire. Their logarithmic lengths are therefore halved.
-/

namespace ZilberPink.Spectrum.Tensor
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Nonempty ι]
local notation "T" => Tensor ι K
local notation "U" => Tensor (Option ι) K

theorem Descends.rational {R : U → U → Prop} {S : T → T → Prop}
    (hd : Descends R S) (k : Bounded R) (f : T →+* ℝ)
    (hf : MonotoneMap S f) (hm : MonotoneMap (· ≤ ·) f) {p q : ι} (h : p ≠ q) (t : ℕ × ℕ) :
    ∃ g : U →+* ℝ, MonotoneMap R g ∧ (∀ x, g (pad x) = f x) ∧
      g (wire none (some p)) ^ (t.1+t.2) = f (wire p q)^t.1 ∧
      g (wire none (some q)) ^ (t.1+t.2) = f (wire p q)^t.2 := by
  let E := {x : T // x ≠ 0} ⊕ Bool
  let w : E → U := Sum.elim (fun x => pad x.val) (fun b => wire none (some (if b then p else q))^(t.1+t.2))
  let v : E → T := Sum.elim (fun x => x.val) (fun b => wire p q^(if b then t.1 else t.2))
  have hv (i : E) : 1 ≤ v i := by
    rcases i with x | b
    · exact bounded.one x.2
    · change (1:T) ≤ wire p q ^ (if b then t.1 else t.2)
      simpa using bounded.pow (one_le_wire (K := K) p q) (if b then t.1 else t.2)
  have hw (i : E) : Paired p q t (w i) (v i) := by
    rcases i with x | (_ | _)
    · exact Paired.padded x.val
    · exact ⟨1, 0, 1, by simp [w, pad_one], by simp [v]⟩
    · exact ⟨1, 1, 0, by simp [w, pad_one], by simp [v]⟩
  obtain ⟨g, hg, he⟩ := realize_paired hd k hf hm h w v hw hv
  refine ⟨g, hg, fun x => ?_, ?_, ?_⟩
  · by_cases hx : x = 0
    · rw [hx, pad_zero, map_zero, map_zero]
    exact he (.inl ⟨x, hx⟩)
  · rw [← map_pow, ← map_pow]; exact he (.inr true)
  · rw [← map_pow, ← map_pow]; exact he (.inr false)

theorem Descends.midpoint {R : U → U → Prop} {S : T → T → Prop}
    (hd : Descends R S) (k : Bounded R) (f : T →+* ℝ)
    (hf : MonotoneMap S f) (hm : MonotoneMap (· ≤ ·) f) {p q : ι} (h : p ≠ q) :
    ∃ g : U →+* ℝ, MonotoneMap R g ∧ (∀ x, g (pad x) = f x) ∧
      g (wire none (some p)) ^ 2 = f (wire p q) ∧
      g (wire none (some q)) ^ 2 = f (wire p q) := by
  simpa using hd.rational k f hf hm h (1, 1)

theorem insert_midpoint (f : T →+* ℝ) (hf : MonotoneMap (· ≤ ·) f) {p q : ι} (h : p ≠ q) :
    ∃ g : U →+* ℝ, MonotoneMap (· ≤ ·) g ∧ (∀ x, g (pad x) = f x) ∧
      g (wire none (some p)) ^ 2 = f (wire p q) ∧
      g (wire none (some q)) ^ 2 = f (wire p q) :=
  descends_exact.midpoint bounded f hf hf h

/-- Distance at scale one, measured by the binary wire. -/
def wireDist (f : T →+* ℝ) (p q : ι) : ℝ := Real.log (f (wire p q)) / Real.log 2

omit [Nonempty ι] in
theorem wireDist_laws (f : T →+* ℝ) (hf : MonotoneMap (· ≤ ·) f) (p q r : ι) :
    0 ≤ wireDist f p q ∧ wireDist f p p = 0 ∧ wireDist f p q = wireDist f q p ∧
      wireDist f p r ≤ wireDist f p q + wireDist f q r := by
  have h (x y : ι) : 1 ≤ f (wire x y) := by simpa using hf _ _ (one_le_wire x y)
  have hp (x y : ι) := zero_lt_one.trans_le (h x y)
  unfold wireDist
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨div_nonneg (Real.log_nonneg (h _ _)) hl.le, by simp [wire_self], by rw [wire_symm p q], ?_⟩
  rw [← add_div, div_le_div_iff_of_pos_right hl, ← Real.log_mul (hp _ _).ne' (hp _ _).ne', ← map_mul]
  exact Real.log_le_log (hp _ _) (hf _ _ (wire_triangle p q r))

omit [Nonempty ι] in
/-- The old pairwise lengths and all evaluations on padded tensors
survive the insertion, even at places with zero pairwise length. -/
theorem midpoint_distances (f : T →+* ℝ) (g : U →+* ℝ) {p q : ι}
    (he : ∀ x, g (pad x) = f x)
    (hp : g (wire none (some p)) ^ 2 = f (wire p q))
    (hq : g (wire none (some q)) ^ 2 = f (wire p q)) :
      (∀ a b, wireDist g (some a) (some b) = wireDist f a b) ∧
      wireDist g none (some p) = wireDist f p q / 2 ∧
      wireDist g none (some q) = wireDist f p q / 2 := by
  refine ⟨fun a b => by rw [wireDist, ← pad_wire, he, wireDist], ?_, ?_⟩
  · unfold wireDist
    rw [← hp, Real.log_pow]
    ring
  · unfold wireDist
    rw [← hq, Real.log_pow]
    ring

theorem Descends.interpolate {R : U → U → Prop} {S : T → T → Prop}
    (hd : Descends R S) (k : Bounded R) (hr : ∀ a b, a ≤ b → R a b)
    (f : T →+* ℝ) (hf : MonotoneMap S f) (hm : MonotoneMap (· ≤ ·) f)
    {p q : ι} (h : p ≠ q) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ g : U →+* ℝ, MonotoneMap R g ∧ (∀ x, g (pad x) = f x) ∧
      (∀ a b, wireDist g (some a) (some b) = wireDist f a b) ∧
      wireDist g none (some p) = t * wireDist f p q ∧
      wireDist g none (some q) = (1-t) * wireDist f p q := by
  have hb : 0 < f (wire p q) :=
    zero_lt_one.trans_le (by simpa using hm _ _ (one_le_wire p q))
  obtain ⟨g, hg, he, hp, hq⟩ := k.interval_extension (hr _ _ (one_le_wire none (some p)))
    (hr _ _ (one_le_wire none (some q))) pad f hb (fun s _ => hd.rational k f hf hm h s)
    (a := t) ⟨ht, ht'⟩
  refine ⟨g, hg, he, fun a b => by rw [wireDist, ← pad_wire, he, wireDist], ?_, ?_⟩
  · rw [wireDist, hp, wireDist, mul_div_assoc]
  · rw [wireDist, hq, wireDist, mul_div_assoc]

theorem interpolate (f : T →+* ℝ) (hf : MonotoneMap (· ≤ ·) f)
    {p q : ι} (h : p ≠ q) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ g : U →+* ℝ, MonotoneMap (· ≤ ·) g ∧ (∀ x, g (pad x) = f x) ∧
      (∀ a b, wireDist g (some a) (some b) = wireDist f a b) ∧
      wireDist g none (some p) = t * wireDist f p q ∧
      wireDist g none (some q) = (1-t) * wireDist f p q :=
  descends_exact.interpolate bounded (fun _ _ h => h) f hf hf h t ht ht'

end
end ZilberPink.Spectrum.Tensor
