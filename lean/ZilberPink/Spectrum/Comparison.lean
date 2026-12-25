import ZilberPink.Spectrum.Archimedean
import Mathlib.Order.Zorn
import Mathlib.Data.Real.Sqrt

/-!
# Cancellation and extension of a semiring preorder

A common summand and a multiplier at least one can be cancelled
in the enlarged preorder. A total extension can preserve
the failure of the comparison of one with zero.
-/

namespace ZilberPink.Spectrum
variable {S : Type*} [CommSemiring S] {R : S → S → Prop}

def Catalytic (R : S → S → Prop) (a b : S) : Prop :=
  ∃ c t : S, R 1 c ∧ R (a*c+t) (b*c+t)

theorem Bounded.le_catalytic (h : Bounded R) : R ≤ Catalytic R :=
  fun _ _ hab => ⟨1, 0, h.refl 1, by simpa using hab⟩

private theorem Bounded.trivial_of_zero (h : Bounded R) (hz : R 1 0) (a b : S) : R a b :=
  h.trans (by simpa using h.mul hz a) (h.zero b)

private theorem Bounded.prod (h : Bounded R) {c d : S} (hc : R 1 c) (hd : R 1 d) : R 1 (c*d) := by
  simpa using h.mul₂ hc hd

theorem Bounded.stable (h : Bounded R) : Stable (Catalytic R) := by
  have he := h.le_catalytic
  have H : Bounded (Catalytic R) := {
    refl := fun a => he _ _ (h.refl a)
    trans := by
      rintro a b e ⟨c, t, hc, hct⟩ ⟨d, u, hd, hdu⟩
      refine ⟨c*d, t*d+u*c, h.prod hc hd, ?_⟩
      apply h.trans (b := b*(c*d)+(t*d+u*c))
      · convert h.add (h.mul hct d) (u*c) using 1 <;> ring
      · convert h.add (h.mul hdu c) (t*d) using 1 <;> ring
    add := by
      rintro a b ⟨c, t, hc, hct⟩ y
      refine ⟨c, t, hc, ?_⟩
      convert h.add hct (y*c) using 1 <;> ring
    mul := by
      rintro a b ⟨c, t, hc, hct⟩ y
      refine ⟨c, t*y, hc, ?_⟩
      convert h.mul hct y using 1 <;> ring
    zero := fun a => he _ _ (h.zero a)
    one := fun ha => he _ _ (h.one ha)
    bound := fun a => (h.bound a).imp (fun _ hn => he _ _ hn)
  }
  refine ⟨H, ?_, ?_⟩
  · rintro a b y ⟨c, t, hc, hct⟩
    exact ⟨c, y*c+t, hc, by simpa [add_mul, add_assoc] using hct⟩
  rintro a b y hy ⟨c, t, hc, hct⟩
  by_cases hz : y = 0
  · exact H.trivial_of_zero (hz ▸ hy) _ _
  exact ⟨y*c, t, h.prod (h.one hz) hc, by simpa [mul_assoc] using hct⟩

/-- Impose the extra inequality p ≤ q on a cancellative preorder. -/
private def impose (R : S → S → Prop) (p q a b : S) : Prop :=
  ∃ t : S, R (a+q*t) (b+p*t)

private theorem le_impose (p q : S) : R ≤ impose R p q :=
  fun _ _ hab => ⟨0, by simpa using hab⟩

private theorem Bounded.impose_self (h : Bounded R) (p q : S) : impose R p q p q :=
  ⟨1, by rw [mul_one, mul_one, add_comm]; exact h.refl _⟩

private theorem Bounded.imposed (h : Bounded R) (p q : S) : Bounded (impose R p q) where
  refl a := le_impose p q _ _ (h.refl a)
  trans := by
    rintro a b c ⟨t, ht⟩ ⟨s, hs⟩
    refine ⟨t+s, h.trans (b := b+p*t+q*s) ?_ ?_⟩
    · simpa only [mul_add, add_assoc] using h.add ht (q*s)
    · convert h.add hs (p*t) using 1 <;> ring
  add := by
    rintro a b ⟨t, ht⟩ d
    refine ⟨t, ?_⟩
    convert h.add ht d using 1 <;> ring
  mul := by
    rintro a b ⟨t, ht⟩ d
    refine ⟨t*d, ?_⟩
    simpa only [add_mul, mul_assoc] using h.mul ht d
  zero a := le_impose p q _ _ (h.zero a)
  one ha := le_impose p q _ _ (h.one ha)
  bound a := (h.bound a).imp (fun _ hn => le_impose p q _ _ hn)

/-- A collapse after imposing b ≤ a detects a strict inequality
in the original stable preorder, with a variable multiplier. -/
private theorem Stable.collapse (h : Stable R) {a b : S}
    (hz : Catalytic (impose R b a) 1 0) : ∃ t : S, R (1+a*t) (b*t) := by
  obtain ⟨c, z, hc, t, ht⟩ := hz
  by_cases he : c = 0
  · subst c
    obtain ⟨u, hu⟩ := hc
    exact ⟨u, by simpa using hu⟩
  refine ⟨t, h.trans (h.add (h.one he) _) (h.add_cancel (c := z) ?_)⟩
  convert ht using 1 <;> ring

private theorem Stable.can_extend (h : Stable R) (hn : ¬R 1 0) (a b : S) :
    ¬ Catalytic (impose R a b) 1 0 ∨ ¬ Catalytic (impose R b a) 1 0 := by
  by_contra! hc
  obtain ⟨s, hs⟩ := h.collapse hc.1
  obtain ⟨t, ht⟩ := h.collapse hc.2
  by_cases he : s = 0
  · exact hn (by simpa [he] using hs)
  have hw := h.toBounded.add₂ (h.mul hs t) (h.mul ht s)
  have hl : R (s+t) 0 := h.add_cancel (c := (a+b)*s*t) (by convert hw using 1 <;> ring)
  exact hn (h.trans (h.trans (h.one he) (h.toBounded.add_right _ _)) hl)

private theorem stable_total (h : Stable R) (hn : ¬R 1 0) :
    ∃ U : S → S → Prop, R ≤ U ∧ Stable U ∧ ¬ U 1 0 ∧ ∀ a b, U a b ∨ U b a := by
  let P := {U : S → S → Prop | Stable U ∧ ¬ U 1 0}
  have hc : ∀ C ⊆ P, IsChain (· ≤ ·) C → ∀ T ∈ C, ∃ D ∈ P, ∀ L ∈ C, L ≤ D := by
    intro C hs hg T hT
    let D := fun a b => ∃ L ∈ C, L a b
    have hj {a b c d : S} (h₁ : D a b) (h₂ : D c d) : ∃ L ∈ C, L a b ∧ L c d := by
      obtain ⟨N, hN, hn₁⟩ := h₁
      obtain ⟨M, hM, hm⟩ := h₂
      rcases hg.total hN hM with hl | hl
      · exact ⟨M, hM, hl _ _ hn₁, hm⟩
      exact ⟨N, hN, hn₁, hl _ _ hm⟩
    have hd : Stable D := {
      refl := fun a => ⟨T, hT, (hs hT).1.refl a⟩
      trans := fun h₁ h₂ => by
        obtain ⟨L, hL, hl, hl'⟩ := hj h₁ h₂
        exact ⟨L, hL, (hs hL).1.trans hl hl'⟩
      add := fun ⟨L, hL, hl⟩ c => ⟨L, hL, (hs hL).1.add hl c⟩
      mul := fun ⟨L, hL, hl⟩ c => ⟨L, hL, (hs hL).1.mul hl c⟩
      zero := fun a => ⟨T, hT, (hs hT).1.zero a⟩
      one := fun ha => ⟨T, hT, (hs hT).1.one ha⟩
      bound := fun a => ((hs hT).1.bound a).imp fun _ hy => ⟨T, hT, hy⟩
      add_cancel := fun ⟨L, hL, hl⟩ => ⟨L, hL, (hs hL).1.add_cancel hl⟩
      mul_cancel := fun h₁ h₂ => by
        obtain ⟨L, hL, hl, hl'⟩ := hj h₁ h₂
        exact ⟨L, hL, (hs hL).1.mul_cancel hl hl'⟩
    }
    exact ⟨D, ⟨hd, fun ⟨L, hL, hl⟩ => (hs hL).2 hl⟩, fun L hL _ _ hl => ⟨L, hL, hl⟩⟩
  obtain ⟨U, hU, ⟨hu, hu₀⟩, hm⟩ := zorn_le_nonempty₀ P hc R ⟨h, hn⟩
  have hx (a b : S) (hy : ¬ Catalytic (impose U a b) 1 0) : U a b := by
    have hv := hu.toBounded.imposed a b
    exact hm ⟨hv.stable, hy⟩ ((le_impose a b).trans hv.le_catalytic) a b
      (hv.le_catalytic _ _ (hu.toBounded.impose_self a b))
  exact ⟨U, hU, hu, hu₀, fun a b => (hu.can_extend hu₀ a b).imp (hx a b) (hx b a)⟩

/-- Strict inequality on the spectrum gives an inequality in
the original preorder, with both kinds of catalyst and one
extra copy of the unit on the smaller side. -/
theorem Bounded.strict (h : Bounded R) {a b : S}
    (hf : ∀ f : S →+* ℝ, MonotoneMap R f → f a < f b) :
    ∃ c z : S, R 1 c ∧ R (1+a*c+z) (b*c+z) := by
  let Q := Catalytic R
  have hQ : Stable Q := h.stable
  let G := impose Q b a
  have hg : Bounded G := hQ.toBounded.imposed b a
  have hw : Catalytic G 1 0 := by
    by_contra hn
    obtain ⟨U, hU, hu, hu', ht⟩ := stable_total hg.stable hn
    obtain ⟨f, hfm⟩ := hu.real_map hu' ht
    have hgu := hg.le_catalytic.trans hU
    have hru : R ≤ U := h.le_catalytic.trans ((le_impose b a).trans hgu)
    exact (hf f (fun x y hxy => hfm x y (hru x y hxy))).not_ge
      (hfm b a (hgu b a (hQ.toBounded.impose_self b a)))
  obtain ⟨t, ht⟩ := hQ.collapse hw
  have hl : ∃ y : S, R 1 y ∧ Q (1+a*y) (b*y) := by
    by_cases he : t = 0
    · have hz : Q 1 0 := by simpa [he] using ht
      exact ⟨1, h.refl _, hQ.toBounded.trivial_of_zero hz _ _⟩
    exact ⟨t, h.one he, ht⟩
  obtain ⟨y, hy, c, z, hc, he⟩ := hl
  refine ⟨y*c, z, h.prod hy hc, h.trans (h.add (h.add hc (a*(y*c))) z) ?_⟩
  simpa only [add_mul, one_mul, mul_assoc] using he

end ZilberPink.Spectrum

/-!
## Strict spectral comparison

A common additive catalyst can be absorbed by repeating an
inequality with positive slack. The resulting multiplicative
catalyst works unchanged for every power.
-/

namespace ZilberPink.Spectrum
variable {S : Type*} [CommSemiring S] {R : S → S → Prop}

private theorem Bounded.iterate (h : Bounded R) {A B z : S} (hl : R (A+z) (B+z)) (n : ℕ) :
    R ((n:S)*A+z) ((n:S)*B+z) := by
  induction n with
  | zero => simpa using h.refl z
  | succ n ih =>
    rw [Nat.cast_succ]
    apply h.trans (b := (n:S)*A+B+z)
    · convert h.add hl ((n:S)*A) using 1 <;> ring
    · convert h.add ih B using 1 <;> ring

private theorem Bounded.absorb (h : Bounded R) {A B z : S} (hb : R 1 B)
    (hl : R (1+A+z) (B+z)) : ∃ n : ℕ, 0 < n ∧ R ((n:S)*A) ((n:S)*B) := by
  obtain ⟨N, hN⟩ := h.bound A
  obtain ⟨M, hM⟩ := h.bound z
  let D := M+1
  let P := D*N
  refine ⟨P+D, by omega, ?_⟩
  rw [Nat.cast_add]
  have ha : R ((D:S)*A) (P:S) := by
    simpa only [P, Nat.cast_mul] using h.mul₂ (h.refl (D:S)) hN
  have hz : R z ((D:S)*B) := by
    have ht := h.mul₂ (h.nat (show M ≤ D by omega)) hb
    rw [mul_one] at ht
    exact h.trans hM ht
  refine h.trans ?_ (h.trans (h.iterate hl P) ?_)
  · refine h.trans ?_ (h.add_right _ z)
    convert h.add ha ((P:S)*A) using 1 <;> ring
  · convert h.add hz ((P:S)*B) using 1 <;> ring

/-- A multiplier at least one witnesses the comparison. -/
theorem Bounded.multiplier (h : Bounded R) {a b : S} (h₁ : R 1 b)
    (hf : ∀ f : S →+* ℝ, MonotoneMap R f → f a < f b) :
    ∃ t : S, R 1 t ∧ R (a*t) (b*t) := by
  obtain ⟨c, z, hc, he⟩ := h.strict hf
  have hb : R 1 (b*c) := by simpa using h.mul₂ h₁ hc
  obtain ⟨n, hn, hl⟩ := h.absorb hb he
  refine ⟨(n:S)*c, ?_, ?_⟩
  · simpa using h.mul₂ (h.nat (show 1 ≤ n from hn)) hc
  · convert hl using 1 <;> ring

/-- Strict comparison at every monotone real spectral point
costs a bounded number of copies, independent of the exponent. -/
theorem Bounded.power_bound (h : Bounded R) {a b : S} (h₁ : R 1 b)
    (hf : ∀ f : S →+* ℝ, MonotoneMap R f → f a < f b) :
    ∃ c : ℕ, ∀ n : ℕ, R (a^n) ((c:S)*b^n) := by
  obtain ⟨t, ht, hl⟩ := h.multiplier h₁ hf
  have hp (n : ℕ) : R (t*a^n) (t*b^n) := by
    induction n with
    | zero => simpa using h.refl t
    | succ n ih =>
      rw [pow_succ, pow_succ]
      apply h.trans (b := t*a^n*b)
      · convert h.mul hl (a^n) using 1 <;> ring
      · simpa only [mul_assoc] using h.mul ih b
  obtain ⟨c, hc⟩ := h.bound t
  exact ⟨c, fun n => h.trans (by simpa using h.mul ht (a^n))
    (h.trans (hp n) (h.mul hc (b^n)))⟩

/-- Noncollapse on the natural numbers guarantees a nonempty spectrum. -/
theorem Bounded.exists_monotone (h : Bounded R) (hnat : ∀ i j : ℕ, R (i:S) (j:S) → i ≤ j) :
    ∃ f : S →+* ℝ, MonotoneMap R f := by
  by_contra! hn
  obtain ⟨_, z, _, hz⟩ := h.strict (a := 0) (b := 0) (fun f hf => (hn f hf).elim)
  simp only [zero_mul, add_zero] at hz
  obtain ⟨M, hM⟩ := h.bound z
  have ht := h.iterate hz (M+1)
  rw [mul_one, mul_zero, zero_add] at ht
  have := hnat _ _ (h.trans (h.add_right _ z) (h.trans ht hM))
  omega

end ZilberPink.Spectrum

/-!
## Strassen comparison with subexponential multiplicity

Apply strict comparison to a long block, allowing two copies
of the larger block. Bound the remainder by a fixed constant.
-/

namespace ZilberPink.Spectrum
variable {S : Type*} [CommSemiring S] {R : S → S → Prop}

def Asymptotic (R : S → S → Prop) (a b : S) : Prop :=
  ∀ u : ℝ, 1 < u → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ c : ℕ, 0 < c ∧ (c:ℝ) < u^n ∧ R (a^n) ((c:S)*b^n)

theorem Bounded.pow (h : Bounded R) {a b : S} (hab : R a b) (n : ℕ) : R (a^n) (b^n) := by
  induction n with
  | zero => simpa using h.refl 1
  | succ n ih => simpa [pow_succ] using h.mul₂ ih hab

private theorem Bounded.blocks (h : Bounded R) {a b : S} (hb : R 1 b)
    (hf : ∀ f : S →+* ℝ, MonotoneMap R f → f a ≤ f b)
    {m : ℕ} (hm : 0 < m) : ∃ C : ℕ, 0 < C ∧
      ∀ n : ℕ, R (a^n) (((C * 2^(n/m):ℕ):S)*b^n) := by
  have hp (n : ℕ) : R 1 (b^n) := by simpa using h.pow hb n
  have hq : R 1 (2*b^m) := by simpa using h.mul₂ (h.nat (show 1 ≤ 2 by decide)) (hp m)
  obtain ⟨c, hc⟩ := h.power_bound (a := a^m) hq (fun f hy => by
    have ht : 0 ≤ f a := by simpa using hy 0 a (h.zero a)
    have hu : 1 ≤ f b := by simpa using hy 1 b hb
    rw [map_pow, map_mul, map_ofNat, map_pow]
    exact (pow_le_pow_left₀ ht (hf f hy) m).trans_lt (by
      have := pow_pos (zero_lt_one.trans_le hu) m
      linarith))
  obtain ⟨L, hL⟩ := h.bound a
  let C := (c+1)*(L+1)^m
  refine ⟨C, by unfold C; positivity, fun n => ?_⟩
  let j := n/m
  let t := n%m
  have he : m*j+t = n := Nat.div_add_mod n m
  have hl := h.pow (h.trans hL (h.nat (Nat.le_add_right L 1))) t
  have hlt : (L+1)^t ≤ (L+1)^m := pow_le_pow_right₀ (by omega) (Nat.mod_lt _ hm).le
  have hs : R (a^t) ((((L+1)^m:ℕ):S)*b^t) := by
    rw [←Nat.cast_pow] at hl
    simpa using h.mul₂ (h.trans hl (h.nat hlt)) (hp t)
  have hc' := h.trans (hc j) (h.mul (h.nat (Nat.le_add_right c 1)) ((2*b^m)^j))
  have hd := h.mul₂ hc' hs
  rw [←pow_mul, ←pow_add, he] at hd
  change R (a^n) (((C*2^j:ℕ):S)*b^n)
  convert hd using 1
  rw [← he, pow_add, pow_mul, mul_pow]
  simp only [C, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- Strassen's comparison theorem for the bounded case. The lower
bound on the second input excludes the zero supply in a nontrivial order. -/
theorem Bounded.asymptotic_iff (h : Bounded R) {a b : S} (hb : R 1 b) :
    Asymptotic R a b ↔ ∀ f : S →+* ℝ, MonotoneMap R f → f a ≤ f b := by
  constructor
  · intro ha f hf
    have hfb : 0 < f b := zero_lt_one.trans_le (by simpa using hf 1 b hb)
    by_contra! hl
    obtain ⟨n, hn⟩ := ha (f a / f b) ((one_lt_div hfb).mpr hl)
    obtain ⟨c, _, hc, hh⟩ := hn n le_rfl
    rw [div_pow] at hc
    have ht := hf _ _ hh
    rw [map_pow, map_mul, map_natCast, map_pow] at ht
    exact ((lt_div_iff₀ (pow_pos hfb n)).mp hc).not_ge ht
  intro hf u hu
  let v := Real.sqrt u
  have hv : 1 < v := by simpa [v] using Real.sqrt_lt_sqrt zero_le_one hu
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2:ℝ) hv
  have hm' : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hm)
  obtain ⟨C, hC, hb'⟩ := h.blocks hb hf hm'
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (C:ℝ) hv
  refine ⟨N, fun n hn => ⟨C*2^(n/m), by positivity, ?_, hb' n⟩⟩
  have hh : (2:ℝ)^(n/m) ≤ v^n := by
    refine (pow_le_pow_left₀ (by norm_num) hm.le _).trans ?_
    rw [←pow_mul]
    exact pow_le_pow_right₀ hv.le (Nat.mul_div_le n m)
  have ht : (C:ℝ) * 2^(n/m) < v^n * v^n :=
    mul_lt_mul (hN.trans_le (pow_le_pow_right₀ hv.le hn)) hh (by positivity) (by positivity)
  rw [←mul_pow, show v*v=u from Real.mul_self_sqrt (zero_le_one.trans hu.le)] at ht
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using ht

end ZilberPink.Spectrum
