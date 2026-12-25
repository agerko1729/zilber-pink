import Mathlib.Analysis.Normed.Ring.Ultra
import ZilberPink.HeckeRatio.Bounds

/-!
# Integral coefficients for the Laurent expansion of the classical invariant
-/

namespace ZilberPink.Legendre.CM.Tate
open Node.HeckeTarget Filter Delta
open private parameter parameter_eq even_series from ZilberPink.CommonPole.IntegralSeries
open scoped Topology
noncomputable section

def inc : O →+* Coeff :=
  Subring.inclusion (show O.toSubring ≤ (algebraicClosure ℚ ℂ).toSubfield.toSubring from
    fun _ h => mem_algebraicClosure_iff.mpr ((show IsIntegral ℤ _ from h).tower_top (A:=ℚ)).isAlgebraic)

@[simp] theorem coe_inc (c : O) : ((inc c : Coeff) : ℂ) = c := rfl

variable {K : Type*} [NormedField K] [IsUltrametricDist K] (φ : Coeff →+* K)

theorem integral_bound (x : O) : ‖φ (inc x)‖ ≤ 1 := by
  have h : IsIntegral ℤ (inc x) :=
    (isIntegral_algebraMap_iff (algebraMap Coeff ℂ).injective).mp x.property
  obtain ⟨p, hp, he⟩ := h
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul] at he
  by_contra! h
  have hn : p.natDegree ≠ 0 := by intro hn; simp [hn] at he
  have hh := congrArg φ (eq_neg_of_add_eq_zero_left he)
  rw [map_sum, map_neg, map_pow] at hh
  obtain ⟨i, hi, hl⟩ := (IsUltrametricDist.isNonarchimedean_norm (R:=K)).finset_image_add_of_nonempty
    (fun i => φ ((algebraMap ℤ Coeff) (p.coeff i) * inc x^i)) (Finset.nonempty_range_iff.mpr hn)
  rw [hh, norm_neg, norm_pow, map_mul, map_pow, norm_mul, norm_pow] at hl
  have hb : ‖φ ((algebraMap ℤ Coeff) (p.coeff i))‖ ≤ 1 := by
    change ‖φ ((p.coeff i:ℤ):Coeff)‖ ≤ 1
    rw [map_intCast]
    exact IsUltrametricDist.norm_intCast_le_one K _
  exact (pow_lt_pow_right₀ h (Finset.mem_range.mp hi)).not_ge
    (hl.trans (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) hb))

abbrev Germ := {f : ℂ → ℂ // Expansion cusp parameter f}

def initial : Germ := by
  let f := cleared (Q 1) 2 (fun z => J z + 768)
  have hf : Term (Q 1) 2 J 1 := (generator Nat.zero_lt_one).leading
  have he : Expansion cusp (Q 1) f := by
    have ht := Expansion.parameter (Q_limit Nat.zero_lt_one) (.of_forall (Q_ne 1))
    exact (hf.series.add ((ht.pow 2).mul (.const (O.natCast_mem 768)))).congr'
      (.of_forall (fun z => by simp [f, cleared, mul_add]))
  exact ⟨f, even_series he (by intro z hz; simp [f, cleared, Q_one_neg, modular_J.shift z hz])⟩

def leading (f : Germ) : O := ⟨f.property.coeff.choose, f.property.coeff.choose_spec.1⟩

theorem tends (f : Germ) : Tendsto f.val cusp (𝓝 (leading f : ℂ)) := f.property.coeff.choose_spec.2

def next (f : Germ) : Germ := ⟨tail parameter f.val (leading f), f.property.next (tends f)⟩

def expansion (f : Germ) (n : ℕ) : Coeff := inc (leading (next^[n] f))

def coeff := expansion initial

theorem coeff_zero : coeff 0 = 1 := by
  have hf : Term (Q 1) 2 J 1 := (generator Nat.zero_lt_one).leading
  have ht := hf.limit.add (((Q_limit Nat.zero_lt_one).pow 2).mul_const 768)
  have h : Tendsto initial.val cusp (𝓝 1) := by
    change Tendsto (fun z => Q 1 z ^ 2 * (J z + 768)) _ _
    simpa [cleared, mul_add] using ht
  exact Subtype.ext (tendsto_nhds_unique (tends initial) h)

theorem coeff_bound (i : ℕ) : ‖φ (coeff i)‖ ≤ 1 := integral_bound φ _

/-- Evaluation on the punctured disk after mapping the coefficients. -/
def j (u : K) := (∑' i, φ (coeff i) * u^i) / u

end
end ZilberPink.Legendre.CM.Tate

/-!
## Transfer of Laurent identities

A jet records a complex cusp expansion and its finite-place remainder.
The remainder after k terms has norm at most the kth power of the
norm of the parameter. No continuity of a field embedding is used.
-/

namespace ZilberPink.Legendre.CM.Tate
open Node.HeckeTarget Filter Delta
open scoped Topology
noncomputable section

variable {K : Type*} [NormedField K] (φ : Coeff →+* K) (p : ℂ → ℂ) (u : K)

def Jet : ℕ → (ℂ → ℂ) → K → Prop
  | 0, _, a => ‖a‖ ≤ 1
  | n+1, f, a => ‖a‖ ≤ 1 ∧ ∃ c : O, Tendsto f cusp (𝓝 (c : ℂ)) ∧
      Jet n (tail p f c) ((a - φ (inc c))/u)

def Pairs (f : ℂ → ℂ) (a : K) := ∀ n, Jet φ p u n f a

variable {φ p u} {f g : ℂ → ℂ} {a b : K} {n : ℕ}

namespace Jet

theorem bound (h : Jet φ p u n f a) : ‖a‖ ≤ 1 := by cases n; exact h; exact h.1

theorem congr' (h : Jet φ p u n f a) (he : f =ᶠ[cusp] g) (ha : a = b) : Jet φ p u n g b := by
  subst b
  induction n generalizing f g a with
  | zero => exact h
  | succ n ih =>
    obtain ⟨h, c, ht, hc⟩ := h
    exact ⟨h, c, ht.congr' he, ih hc (he.mono fun z hz => by simp [tail, hz])⟩

theorem lower (h : Jet φ p u (n+1) f a) : Jet φ p u n f a := by
  induction n generalizing f a with
  | zero => exact h.1
  | succ n ih =>
    obtain ⟨h, c, ht, hc⟩ := h
    exact ⟨h, c, ht, ih hc⟩

theorem zero_bound (h : Jet φ p u n f a) (hu : u ≠ 0) (he : ∀ᶠ z in cusp, f z = 0) :
    ‖a‖ ≤ ‖u‖^n := by
  induction n generalizing f a with
  | zero => simpa using h.bound
  | succ n ih =>
    obtain ⟨_, c, ht, h⟩ := h
    have hc : c = 0 := Subtype.ext (tendsto_nhds_unique (ht.congr' he) tendsto_const_nhds)
    subst c
    have hb := ih h (he.mono fun z hz => by simp [tail, hz])
    simpa [pow_succ] using (div_le_iff₀ (norm_pos_iff.mpr hu)).mp
      (show ‖a‖ / ‖u‖ ≤ ‖u‖^n by simpa [norm_div] using hb)

variable [IsUltrametricDist K]

theorem const (c : O) (n : ℕ) : Jet φ p u n (fun _ => (c:ℂ)) (φ (inc c)) := by
  induction n generalizing c with
  | zero => exact integral_bound φ c
  | succ n ih =>
    exact ⟨integral_bound φ c, c, tendsto_const_nhds,
      (ih 0).congr' (.of_forall fun _ => by simp [tail]) (by simp)⟩

theorem add (h : Jet φ p u n f a) (k : Jet φ p u n g b) :
    Jet φ p u n (fun z => f z + g z) (a+b) := by
  induction n generalizing f a g b with
  | zero => exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le h k)
  | succ n ih =>
    obtain ⟨h, c, ht, hc⟩ := h
    obtain ⟨k, d, hu, hd⟩ := k
    exact ⟨(IsUltrametricDist.norm_add_le_max a b).trans (max_le h k), c+d, ht.add hu,
      (ih hc hd).congr' (.of_forall fun _ => by simp only [tail, Subalgebra.coe_add]; ring)
        (by rw [map_add, map_add]; ring)⟩

theorem mul (h : Jet φ p u n f a) (k : Jet φ p u n g b) :
    Jet φ p u n (fun z => f z * g z) (a*b) := by
  induction n generalizing f a g b with
  | zero => exact (norm_mul_le _ _).trans (mul_le_one₀ h (norm_nonneg _) k)
  | succ n ih =>
    have h' := k.lower
    obtain ⟨h, c, ht, hc⟩ := h
    obtain ⟨k, d, hu, hd⟩ := k
    exact ⟨(norm_mul_le _ _).trans (mul_le_one₀ h (norm_nonneg _) k), c*d, ht.mul hu,
      ((ih hc h').add (ih (const c n) hd)).congr'
        (.of_forall fun _ => by simp only [tail, Subalgebra.coe_mul]; ring)
        (by rw [map_mul, map_mul]; ring)⟩

end Jet

namespace Pairs

theorem zero (h : Pairs φ p u f a) (hu : u ≠ 0) (hU : ‖u‖ < 1) (he : ∀ᶠ z in cusp, f z = 0) :
    a = 0 := by
  have := ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hU)
    (.of_forall fun n => (h n).zero_bound hu he)
  exact norm_eq_zero.mp (le_antisymm this (norm_nonneg _))

theorem congr' (h : Pairs φ p u f a) (he : f =ᶠ[cusp] g) (ha : a = b) : Pairs φ p u g b :=
  fun n => (h n).congr' he ha

variable [IsUltrametricDist K]

theorem const (c : O) : Pairs φ p u (fun _ => (c:ℂ)) (φ (inc c)) := Jet.const c

theorem param (ht : Tendsto p cusp (𝓝 0)) (hn : ∀ z, p z ≠ 0) (hu : u ≠ 0) (hU : ‖u‖ < 1) :
    Pairs φ p u p u := by
  rintro (_|n)
  · exact hU.le
  exact ⟨hU.le, 0, ht, (Jet.const 1 n).congr' (.of_forall fun z => by simp [tail, hn z]) (by simp [hu])⟩

theorem mul (h : Pairs φ p u f a) (k : Pairs φ p u g b) :
    Pairs φ p u (fun z => f z * g z) (a*b) := fun n => (h n).mul (k n)

theorem add (h : Pairs φ p u f a) (k : Pairs φ p u g b) :
    Pairs φ p u (fun z => f z + g z) (a+b) := fun n => (h n).add (k n)

theorem pow (h : Pairs φ p u f a) (n : ℕ) : Pairs φ p u (fun z => f z^n) (a^n) := by
  induction n with
  | zero => simpa using const (φ:=φ) (p:=p) (u:=u) 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

end Pairs
end
end ZilberPink.Legendre.CM.Tate

/-!
## Algebra of the transferred Laurent expansions
-/

namespace ZilberPink.Legendre.CM.Tate
open Node.HeckeTarget Filter Delta Polynomial
open scoped Topology
noncomputable section

variable {K : Type*} [NormedField K] {φ : Coeff →+* K}
    {p f g : ℂ → ℂ} {u a b : K}

theorem Jet.forget {n : ℕ} (h : Jet φ p u n f a) : CM.Jet cusp p n f := by
  induction n generalizing f a with
  | zero => trivial
  | succ n ih =>
    obtain ⟨_, c, ht, h⟩ := h
    exact ⟨c, c.property, ht, ih h⟩

def Transfers (φ : Coeff →+* K) (p : ℂ → ℂ) (u : K) (f : ℂ → ℂ) (a : K) : Prop :=
  ∃ k, Pairs φ p u (cleared p k f) (u^k * a)

namespace Transfers

theorem zero (h : Transfers φ p u f a) (hu : u ≠ 0) (hU : ‖u‖ < 1)
    (he : ∀ᶠ z in cusp, f z = 0) : a = 0 := by
  obtain ⟨k, h⟩ := h
  have h' := h.zero hu hU (he.mono fun z hz => by simp [cleared, hz])
  exact (mul_eq_zero.mp h').resolve_left (pow_ne_zero _ hu)

variable [IsUltrametricDist K]

theorem const (c : O) : Transfers φ p u (fun _ => (c:ℂ)) (φ (inc c)) :=
  ⟨0, (Pairs.const c).congr' (.of_forall fun z => by simp [cleared]) (by simp)⟩

theorem mul (h : Transfers φ p u f a) (k : Transfers φ p u g b) :
    Transfers φ p u (fun z => f z * g z) (a*b) := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, k⟩ := k
  exact ⟨n+m, (h.mul k).congr' (.of_forall fun z => by simp only [cleared, pow_add]; ring) (by ring)⟩

theorem add (h : Transfers φ p u f a) (k : Transfers φ p u g b) (hp : Pairs φ p u p u) :
    Transfers φ p u (fun z => f z + g z) (a+b) := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, k⟩ := k
  exact ⟨n+m, ((h.mul (hp.pow m)).add (k.mul (hp.pow n))).congr'
    (.of_forall fun z => by simp only [cleared, pow_add]; ring) (by ring)⟩

theorem sub (h : Transfers φ p u f a) (k : Transfers φ p u g b) (hp : Pairs φ p u p u) :
    Transfers φ p u (fun z => f z - g z) (a-b) := by
  simpa [sub_eq_add_neg] using h.add ((const (-1)).mul k) hp

theorem prod {I : Type} (s : Finset I) {F : I → ℂ → ℂ} {b : I → K}
    (h : ∀ i, Transfers φ p u (F i) (b i)) :
    Transfers φ p u (fun z => ∏ i ∈ s, F i z) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (φ:=φ) (p:=p) (u:=u) 1
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

theorem polynomial (h : Transfers φ p u f a) (hp : Pairs φ p u p u) (P : Polynomial O) :
    Transfers φ p u (fun z => aeval (f z) P) (eval₂ (φ.comp inc) a P) := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => simpa only [map_add, eval₂_add] using hf.add hg hp
  | monomial n c =>
    have hh : Transfers φ p u (fun z => f z^n) (a^n) := by
      induction n with
      | zero => simpa using const (φ:=φ) (p:=p) (u:=u) 1
      | succ n ih => simpa only [pow_succ] using ih.mul h
    simp only [aeval_def, eval₂_monomial]
    exact (const c).mul hh

end Transfers
end
end ZilberPink.Legendre.CM.Tate
