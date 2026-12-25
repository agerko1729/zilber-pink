import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import ZilberPink.Spectrum.Comparison

/-!
# Separating prescribed positive values from the spectrum

Compactness gives finitely many separating coordinates. For each
coordinate X we use the square (mX-n)² divided by X. Its negative
term is constant. Clearing denominators leaves a single monomial
with a positive natural coefficient on one side of the comparison.
-/

namespace ZilberPink.Spectrum

open Set
variable {S T : Type*} [CommSemiring S] [CommSemiring T] {R : S → S → Prop} {U : T → T → Prop}

/-- The monotone real semiring homomorphisms with the topology of pointwise convergence. -/
def spectrum (R : S → S → Prop) : Set (S → ℝ) :=
  {v | ∃ f : S →+* ℝ, MonotoneMap R f ∧ ⇑f = v}

private theorem closed_spectrum (R : S → S → Prop) : IsClosed (spectrum R) := by
  apply isClosed_of_closure_subset
  intro v hv
  have he (a b : (S → ℝ) → ℝ) (ha : Continuous a) (hb : Continuous b)
      (h : ∀ f : S →+* ℝ, a f = b f) : a v = b v :=
    closure_minimal (s := spectrum R) (by rintro _ ⟨f, _, rfl⟩; exact h f) (isClosed_eq ha hb) hv
  let f : S →+* ℝ :=
    { toFun := v
      map_zero' := he _ _ (continuous_apply 0) continuous_const (fun f => f.map_zero)
      map_one' := he _ _ (continuous_apply 1) continuous_const (fun f => f.map_one)
      map_add' := fun x y => he _ _ (continuous_apply (x + y))
        ((continuous_apply x).add (continuous_apply y)) (fun f => f.map_add x y)
      map_mul' := fun x y => he _ _ (continuous_apply (x * y))
        ((continuous_apply x).mul (continuous_apply y)) (fun f => f.map_mul x y) }
  refine ⟨f, fun x y hxy => ?_, rfl⟩
  have hc : IsClosed {v : S → ℝ | v x ≤ v y} := isClosed_le (continuous_apply x) (continuous_apply y)
  exact closure_minimal (s := spectrum R) (by rintro _ ⟨g, hg, rfl⟩; exact hg x y hxy) hc hv

theorem Bounded.compact_spectrum (h : Bounded R) : IsCompact (spectrum R) := by
  choose n hn using h.bound
  refine (isCompact_pi_infinite (fun x => isCompact_Icc (a := (0 : ℝ)) (b := (n x : ℝ)))).of_isClosed_subset
    (closed_spectrum R) ?_
  rintro _ ⟨f, hf, rfl⟩ x
  exact ⟨by simpa using hf _ _ (h.zero x), by simpa using hf _ _ (hn x)⟩

variable {ι : Type*}

def monomial (w : ι → S) (s : Multiset ι) : S := (s.map w).prod

/-- Repetitions give the natural coefficients of the polynomial. -/
def polynomial (w : ι → S) : Multiset (Multiset ι) →+ S where
  toFun p := (p.map (monomial w)).sum
  map_zero' := by simp
  map_add' _ _ := by simp

theorem map_monomial (g : S →+* T) (w : ι → S) (s : Multiset ι) :
    g (monomial w s) = monomial (g ∘ w) s := by
  simp only [monomial, map_multiset_prod, Multiset.map_map]

theorem map_polynomial (g : S →+* T) (w : ι → S) (p : Multiset (Multiset ι)) :
    g (polynomial w p) = polynomial (g ∘ w) p := by
  change g ((p.map _).sum) = (p.map _).sum
  rw [map_multiset_sum, Multiset.map_map, show g ∘ monomial w = monomial (g ∘ w) from
    funext (map_monomial g w)]

theorem Bounded.one_monomial (h : Bounded R) {w : ι → S} (hw : ∀ i, R 1 (w i)) (s : Multiset ι) :
    R 1 (monomial w s) := by
  induction s using Multiset.induction_on with
  | empty => simpa [monomial] using h.refl 1
  | cons i s ih => simpa [monomial] using h.mul₂ (hw i) ih

theorem Bounded.one_polynomial (h : Bounded R) {w : ι → S} (hw : ∀ i, R 1 (w i))
    {s : Multiset ι} {p : Multiset (Multiset ι)} (hs : s ∈ p) : R 1 (polynomial w p) := by
  obtain ⟨q, rfl⟩ := Multiset.exists_cons_of_mem hs
  simpa [polynomial] using h.trans (h.one_monomial hw s) (h.add_right _ (polynomial w q))

variable (w : ι → T) (y : ι → ℝ)

private theorem finite_gap (k : Bounded U)
    (hn : ¬ ∃ F : T →+* ℝ, MonotoneMap U F ∧ ∀ i, F (w i) = y i) :
    ∃ A : Finset (ι × ℕ), ∀ F : T →+* ℝ, MonotoneMap U F →
      ∃ i ∈ A, 1 < (i.2 : ℝ) * |F (w i.1) - y i.1| := by
  let G := fun i : ι × ℕ => {v : T → ℝ | 1 < (i.2 : ℝ) * |v (w i.1) - y i.1|}
  have ho (i : ι × ℕ) : IsOpen (G i) :=
    isOpen_lt continuous_const (continuous_const.mul ((continuous_apply (w i.1)).sub continuous_const).abs)
  have hc : spectrum U ⊆ ⋃ i, G i := by
    rintro _ ⟨F, hF, rfl⟩
    have he : ∃ i, F (w i) ≠ y i := by
      by_contra! he
      exact hn ⟨F, hF, he⟩
    obtain ⟨i, hi⟩ := he
    obtain ⟨n, hh⟩ := exists_nat_gt (1 / |F (w i) - y i|)
    exact mem_iUnion_of_mem (i, n) ((div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hi))).mp hh)
  obtain ⟨A, hA⟩ := k.compact_spectrum.elim_finite_subcover G ho hc
  refine ⟨A, fun F hF => ?_⟩
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hA ⟨F, hF, rfl⟩)
  exact ⟨i, hi, hx⟩

private noncomputable def squares (A : Finset (ι × ℕ)) (m n : ι × ℕ → ℕ) (v : ι → ℝ) :=
  ∑ i ∈ A, ((m i : ℝ) * v i.1 - n i) ^ 2 / v i.1

private theorem square_gap (k : Bounded U) (hy : ∀ i, 0 < y i)
    (hn : ¬ ∃ F : T →+* ℝ, MonotoneMap U F ∧ ∀ i, F (w i) = y i) :
    ∃ (A : Finset (ι × ℕ)) (m n : ι × ℕ → ℕ) (C : ℕ), squares A m n y < C ∧
      ∀ F : T →+* ℝ, MonotoneMap U F → (∀ i, 0 < F (w i)) → (C : ℝ) < squares A m n (F ∘ w) := by
  obtain ⟨A, hA⟩ := finite_gap w y k hn
  choose B hB using fun i => k.bound (w i)
  obtain ⟨C, hC⟩ := exists_nat_gt (∑ i ∈ A, 1 / y i.1)
  let m (i : ι × ℕ) := (C * B i.1 + 2) * i.2
  let n (i : ι × ℕ) := ⌊(m i : ℝ) * y i.1⌋₊
  let E (v : ι → ℝ) (i : ι × ℕ) := (m i : ℝ) * v i.1 - n i
  have hu (i : ι × ℕ) : |E y i| ≤ 1 :=
    Nat.abs_sub_floor_le (mul_nonneg (Nat.cast_nonneg _) (hy i.1).le)
  refine ⟨A, m, n, C, ?_, ?_⟩
  · refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) hC
    apply div_le_div_of_nonneg_right _ (hy i.1).le
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hu i) 2
  intro F hF hf
  let v := F ∘ w
  obtain ⟨i, hi, hx⟩ := hA F hF
  let D := (C : ℝ) * B i.1
  have hD : 0 ≤ D := by unfold D; positivity
  have hd : D + 2 < |E v i - E y i| := by
    have hx' := mul_lt_mul_of_pos_left hx (show 0 < D + 2 by positivity)
    rw [show E v i - E y i = (m i : ℝ) * (F (w i.1) - y i.1) by unfold E v; rw [Function.comp_apply]; ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    simpa only [D, m, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, mul_assoc, mul_one] using hx'
  have hl : D + 1 < |E v i| := by linarith only [hd, hu i, abs_sub (E v i) (E y i)]
  have hh : |E v i| ≤ E v i ^ 2 := by
    rw [← sq_abs, pow_two]
    exact le_mul_of_one_le_left (abs_nonneg _) ((le_add_of_nonneg_left hD).trans hl.le)
  have ht : (C : ℝ) * v i.1 ≤ D :=
    mul_le_mul_of_nonneg_left (by simpa [v] using hF _ _ (hB i.1)) (Nat.cast_nonneg _)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j => E v j ^ 2 / v j.1)
    (fun j _ => div_nonneg (sq_nonneg _) (hf j.1).le) hi)
  apply (lt_div_iff₀ (show 0 < v i.1 from hf i.1)).mpr
  linarith only [hl, hh, ht]

private theorem clear_squares (A : Finset (ι × ℕ)) (m n : ι × ℕ → ℕ) (C : ℕ) :
    ∃ (p : Multiset (Multiset ι)) (c : ℕ) (s : Multiset ι), 0 < c ∧ s ∈ p ∧
      ∀ (v : ι → ℝ), (∀ i, 0 < v i) →
        polynomial v p - c * monomial v s = (squares A m n v - C) * monomial v s := by
  classical
  let s := A.val.map Prod.fst
  let t (i : ι × ℕ) := 2 * m i * n i
  let q (i : ι × ℕ) := Multiset.replicate (m i ^ 2) (i.1 ::ₘ s) + Multiset.replicate (n i ^ 2) (s.erase i.1)
  let c := 1 + C + ∑ i ∈ A, t i
  let p := s ::ₘ ∑ i ∈ A, q i
  refine ⟨p, c, s, by unfold c; omega, Multiset.mem_cons_self .., fun v hv => ?_⟩
  have he (i : ι × ℕ) (hi : i ∈ A) :
      polynomial v (q i) =
        (((m i : ℝ) * v i.1 - n i) ^ 2 / v i.1 + t i) * monomial v s := by
    have hm : i.1 ∈ s := Multiset.mem_map.mpr ⟨i, hi, rfl⟩
    have hs : monomial v s = v i.1 * monomial v (s.erase i.1) := by
      calc
        _ = monomial v (i.1 ::ₘ s.erase i.1) := by rw [Multiset.cons_erase hm]
        _ = _ := by simp [monomial]
    have hh : polynomial v (q i) = (m i : ℝ) ^ 2 * (v i.1 * monomial v s) +
        (n i : ℝ) ^ 2 * monomial v (s.erase i.1) := by
      simp [q, polynomial, monomial, nsmul_eq_mul]
    rw [hh, hs, ← mul_assoc (_ / _ + _), add_mul, div_mul_cancel₀ _ (hv i.1).ne']
    simp only [t, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hp : polynomial v p = monomial v s + ∑ i ∈ A, polynomial v (q i) := by
    rw [← map_sum]
    change (Multiset.map _ (s ::ₘ ∑ i ∈ A, q i)).sum = _
    rw [Multiset.map_cons, Multiset.sum_cons]
    rfl
  rw [hp, Finset.sum_congr rfl he, ← Finset.sum_mul, Finset.sum_add_distrib]
  simp only [squares, c, Nat.cast_sum, Nat.cast_add, Nat.cast_one]
  ring

/-- A monomial with a positive natural coefficient strictly exceeds
a polynomial at the prescribed values. The strict reverse inequality
holds at every spectral point. -/
theorem Bounded.separate_positive (k : Bounded U) (w : ι → T) (hw : ∀ i, w i ≠ 0)
    (y : ι → ℝ) (hy : ∀ i, 0 < y i)
    (hn : ¬ ∃ F : T →+* ℝ, MonotoneMap U F ∧ ∀ i, F (w i) = y i) :
    ∃ (p : Multiset (Multiset ι)) (c : ℕ) (s : Multiset ι), 0 < c ∧ s ∈ p ∧
      polynomial y p < c * monomial y s ∧
      ∀ F : T →+* ℝ, MonotoneMap U F → c * monomial (F ∘ w) s < polynomial (F ∘ w) p := by
  obtain ⟨A, m, n, C, hl, hu⟩ := square_gap w y k hy hn
  obtain ⟨p, c, s, hc, hs, he⟩ := clear_squares A m n C
  have hp (v : ι → ℝ) (hv : ∀ i, 0 < v i) : 0 < monomial v s := by
    apply Multiset.prod_pos
    intro a ha
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha
    exact hv i
  refine ⟨p, c, s, hc, hs, sub_neg.mp ?_, fun F hF => sub_pos.mp ?_⟩
  · rw [he y hy]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hl) (hp y hy)
  have hv (i) : 0 < F (w i) := zero_lt_one.trans_le (by simpa using hF _ _ (k.one (hw i)))
  rw [he (F ∘ w) hv]
  exact mul_pos (sub_pos.mpr (hu F hF hv)) (hp _ hv)

end ZilberPink.Spectrum

/-!
## Extending a spectral point along an order-reflecting homomorphism

Shift each prescribed value by one so it is positive. If these
values admit no extension, a strict comparison in the target
spectrum gives a power bound. Reflection pulls this bound back
to the source, where the prescribed values reverse the comparison.
-/

namespace ZilberPink.Spectrum
variable {S T : Type*} [CommSemiring S] [CommSemiring T] {R : S → S → Prop} {U : T → T → Prop}

/-- Order reflection suffices. The homomorphism need not preserve the preorder. -/
theorem Bounded.extend (h : Bounded R) (k : Bounded U) (g : S →+* T) (f : S →+* ℝ)
    (hf : MonotoneMap R f) (href : ∀ a b, U (g a) (g b) → R a b) :
    ∃ F : T →+* ℝ, MonotoneMap U F ∧ F.comp g = f := by
  by_contra hn
  let v := fun x : S => 1 + x
  have hr (x) : R 1 (v x) := h.add_right _ _
  have hu (x) : U 1 (g (v x)) := by simpa [v] using k.add_right 1 (g x)
  have hy (x) : 0 < f (v x) := zero_lt_one.trans_le (by simpa using hf _ _ (hr x))
  have hw (x) : g (v x) ≠ 0 := by
    intro he
    have ht := href (v x) 0 (by rw [he, map_zero]; exact k.refl _)
    exact (hy x).not_ge (by simpa using hf _ _ ht)
  obtain ⟨p, c, s, _, hs, hl, hh⟩ := k.separate_positive (g ∘ v) hw (f ∘ v) hy (by
    rintro ⟨F, hF, he⟩
    exact hn ⟨F, hF, RingHom.ext (fun x => by simpa [v] using he x)⟩)
  let a := (c : S) * monomial v s
  let b := polynomial v p
  have hab : f b < f a := by simpa only [a, b, map_mul, map_natCast, map_monomial, map_polynomial] using hl
  have hp : 0 < f b := zero_lt_one.trans_le (by simpa using hf _ _ (h.one_polynomial hr hs))
  have hb : U 1 (g b) := by
    rw [show g b = polynomial (g ∘ v) p from map_polynomial g v p]
    exact k.one_polynomial hu hs
  obtain ⟨C, hC⟩ := k.power_bound (a := g a) hb (fun F hF => by
    simpa only [a, b, map_mul, map_natCast, map_monomial, map_polynomial] using hh F hF)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C : ℝ) ((one_lt_div hp).mpr hab)
  have ht : U (g (a ^ n)) (g ((C : S) * b ^ n)) := by
    simpa only [map_mul, map_pow, map_natCast] using hC n
  have he := hf _ _ (href _ _ ht)
  rw [map_mul, map_pow, map_pow, map_natCast] at he
  rw [div_pow, lt_div_iff₀ (pow_pos hp n)] at hn
  exact hn.not_ge he

end ZilberPink.Spectrum
