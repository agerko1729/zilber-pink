import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import ZilberPink.Spectrum.Subwords
import ZilberPink.Spectrum.Placement
import ZilberPink.Spectrum.Reassembly

/-!
# Direct-sum error estimates without an exponential loss

Only one count pattern contributes to any given entry.
If the summand tags disagree across legs, every term vanishes.
-/

namespace ZilberPink.Spectrum.Raw
open scoped NumberField
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Nonempty ι]
  {A B Z : Raw ι K} {w l n : ℕ} {P : Blocks n}

theorem pattern_error (r : Pattern P → ℕ) (a : ∀ p, Fin (r p) → K)
    (L : ∀ p, Fin (r p) → Maps A B p.left)
    (hx : ∀ p x, Accurate (w+l) n ((A.power p.left).val x - output (a p) (L p) x))
    (hz : ∀ m x, DyadicBound l m ((Z.power m).val x)) (x : ((A.plus Z).power n).Index) :
    Accurate w n (((A.plus Z).power n).val x -
      ∑ t : Σ p, Fin (r p), a t.1 t.2 * response (liftMaps t.1.layout Z (L t.1 t.2)) x) := by
  classical
  let tag := fun i => Sum.isLeft ∘ x i
  let i := Classical.arbitrary ι
  let f := fun p : Pattern P => ∑ j, a p j * response (liftMaps p.layout Z (L p j)) x
  rw [Fintype.sum_sigma]
  change Accurate w n (_ - ∑ p, f p)
  have off (p : Pattern P) (h : ¬ ∃ t : p.Tags, ∀ j, tag j = wordTag (p.layout t)) : f p = 0 := by
    have ho : ¬ ∃ t u v, x = zipIndex (p.layout t) u v := by
      rintro ⟨t, u, v, rfl⟩
      exact h ⟨t, fun j => tag_zipWord _ _ _⟩
    exact Finset.sum_eq_zero (fun j _ => mul_eq_zero_of_right _ (response_off p.injective _ ho))
  by_cases hc : ∀ j, tag j = tag i
  · obtain ⟨p, ⟨t, ht⟩, hp⟩ := Pattern.unique P (tag i)
    obtain ⟨u, v, he⟩ := exists_zipIndex (fun j => (hc j).trans ht.symm)
    have hf : ∑ p', f p' = f p := by
      apply Finset.sum_eq_single p
      · intro q _ hq
        apply off
        rintro ⟨s, hs⟩
        exact hq (hp q ⟨s, (hs i).symm⟩)
      simp
    rw [hf]
    simp only [f, he, val_zip, response_zip p.injective, ← mul_assoc, ← Finset.sum_mul, ← sub_mul]
    rw [mul_comm]
    have hm : p.right ≤ n := by have := p.total; omega
    exact Accurate.mul ((hz _ v).weaken (Nat.mul_le_mul_left l hm)) (hx p u)
  push Not at hc
  obtain ⟨j, hj⟩ := hc
  have hf (p : Pattern P) : f p = 0 := by
    apply off
    rintro ⟨t, ht⟩
    exact hj ((ht j).trans (ht i).symm)
  rw [val_off hj]
  simpa only [hf, Finset.sum_const_zero, sub_self] using Accurate.zero (K := K) w n

end
end ZilberPink.Spectrum.Raw

/-! ## An arbitrarily small exponential rate for the count patterns -/

namespace ZilberPink.Spectrum

theorem pattern_length (v : ℝ) (hv : 1 < v) (b : ℕ) :
    ∃ d : ℕ, 0 < d ∧ b ≤ d ∧ (3*(d:ℝ)+1) ≤ v^d := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (6/(v-1)) hv
  let m := k + b + 1
  refine ⟨m+m, by unfold m; omega, by unfold m; omega, ?_⟩
  have hl := hk.le.trans (pow_le_pow_right₀ hv.le (show k ≤ m by unfold m; omega))
  have h₁ := (div_le_iff₀ (sub_pos.mpr hv)).mp hl
  have h₂ : 1 + m*(v-1) ≤ v^m := by
    simpa using one_add_mul_le_pow (show (-2:ℝ) ≤ v-1 by linarith) m
  have h₃ : 1 ≤ v^m := one_le_pow₀ hv.le
  rw [Nat.cast_add, pow_add]
  nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans h₃)]

theorem pattern_count {n d : ℕ} {v : ℝ} (hv : 1 ≤ v) (hb : 3*(d:ℝ)+1 ≤ v^d)
    (P : Blocks n) (hl : ∀ j, d ≤ P.length j ∧ P.length j ≤ 3*d) :
    (Fintype.card (Pattern P) : ℝ) ≤ v^n := by
  have hs : ∑ j, P.length j = n := by simpa [Fintype.card_sigma] using Fintype.card_congr P.pos
  have hb' (j) : ((P.length j + 1 : ℕ) : ℝ) ≤ v^P.length j := by
    refine le_trans ?_ (hb.trans (pow_le_pow_right₀ hv (hl j).1))
    exact_mod_cast Nat.add_le_add_right (hl j).2 1
  simp only [Pattern, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
  refine (Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j _ => hb' j)).trans_eq ?_
  rw [Finset.prod_pow_eq_pow_sum, hs]

end ZilberPink.Spectrum

/-!
## Blocked comparison is stable under direct sums

Group the seeds before counting active positions. The rate is
split between count patterns and terms of the subword test.
-/

namespace ZilberPink.Spectrum.Raw
open scoped NumberField
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  [Field K] [NumberField K] {A B : Raw ι K}

theorem Blocked.plus_right (h : Blocked A B) (Z : Raw ι K)
    (hZ : ∀ x, ∃ a : 𝓞 K, Z.val x = (a:K)) : Blocked (A.plus Z) (B.plus Z) := by
  classical
  intro u hu w b
  let v := Real.sqrt u
  have hv : 1 < v := by simpa [v] using Real.sqrt_lt_sqrt zero_le_one hu
  have he : v*v = u := Real.mul_self_sqrt (zero_le_one.trans hu.le)
  obtain ⟨l, hz⟩ := power_dyadic Z hZ
  obtain ⟨d, hd, hb, hv'⟩ := pattern_length v hv b
  obtain ⟨D, e, N, F, hsub⟩ := h.subwords v hv (w+l) (3*d)
  refine ⟨3*d*(D+1), e, max N d, insert 0 (insert 1 F), fun n hn s hs hsize => ?_⟩
  obtain ⟨P, hP, hg⟩ := Blocks.intervals hd (by omega) s hs (fun t ht => (hsize t ht).trans hb)
  have hl (j) := (hg j).2
  have test (p : Pattern P) := hsub n (by omega) p.left (by have := p.total; omega)
    p.seeds p.seeds_partition (p.seed_length hl)
  choose r a L hr ha hL hx using test
  let I := Σ p, Fin (r p)
  have hc : (Fintype.card I : ℝ) ≤ u^n := by
    simp only [I, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
    refine (Finset.sum_le_sum (fun p _ => hr p)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← he, mul_pow]
    exact mul_le_mul_of_nonneg_right (pattern_count hv.le hv' P hg) (pow_nonneg (zero_le_one.trans hv.le) n)
  refine blocked_test (fun t : I => a t.1 t.2) (fun t => liftMaps t.1.layout Z (L t.1 t.2)) hc
    (fun t => ha _ _) (fun t => factors_lift P hP hl t.1 Z (hL _ _)) (pattern_error r a L hx hz)

end
end ZilberPink.Spectrum.Raw

/-!
## Blocked comparison on the tensor semiring

Scaling one leg clears all denominators without changing the tensor
class. This allows integral representatives for the common summands
and factors in the two semiring operations.
-/

namespace ZilberPink.Spectrum
open scoped NumberField
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

namespace Raw
open private clear_table from ZilberPink.Spectrum.IntegralMaps

private theorem scale_restr [Nonempty ι] (A : Raw ι K) (f g : A.Index → K) (v : K) (h : ∀ x, f x = v * g x) :
    Restr {A with val := f} {A with val := g} := by
  classical
  let j := Classical.arbitrary ι
  refine ⟨fun i x y => (if i = j then v else 1) * (if y = x then 1 else 0), fun x => ?_⟩
  change f x = ∑ y : A.Index, (∏ i, (if i = j then v else 1) * (if y i = x i then 1 else 0)) * g y
  simp_rw [Finset.prod_mul_distrib]
  simp [Fintype.prod_boole, ← funext_iff, h]

theorem integral_rep [NumberField K] [Nonempty ι] (A : Raw ι K) :
    ∃ Z : Raw ι K, A.Same Z ∧ ∀ x, ∃ a : 𝓞 K, Z.val x = (a : K) := by
  obtain ⟨D, hd, h⟩ := clear_table A.val
  let f := fun x => (D : K) * A.val x
  have he : (D : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  refine ⟨{A with val := f}, ⟨?_, scale_restr A f A.val D (fun _ => rfl)⟩, fun x => ?_⟩
  · exact scale_restr A A.val f (D : K)⁻¹ (fun _ => by simp [f, he])
  obtain ⟨a, ha⟩ := h x
  exact ⟨a, ha.symm⟩

theorem unit_rep [Nonempty ι] (A : Raw ι K) (h : ∃ x, A.val x ≠ 0) :
    ∃ Z : Raw ι K, A.Same Z ∧ ∃ x, Z.val x = 1 := by
  obtain ⟨y, hy⟩ := h
  let f := fun x => (A.val y)⁻¹ * A.val x
  refine ⟨{A with val := f}, ⟨?_, scale_restr A f A.val _ (fun _ => rfl)⟩, y, ?_⟩
  · exact scale_restr A A.val f (A.val y) (fun _ => by simp [f, hy])
  exact inv_mul_cancel₀ hy

end Raw

namespace Tensor
variable [NumberField K] [Nontrivial ι]
local notation "T" => Tensor ι K

def blocked : T → T → Prop :=
  Quotient.lift₂ Raw.Blocked fun _ _ _ _ h g =>
    propext ⟨fun l => (Raw.Blocked.of_restr h.2).trans (l.trans (Raw.Blocked.of_restr g.1)),
      fun l => (Raw.Blocked.of_restr h.1).trans (l.trans (Raw.Blocked.of_restr g.2))⟩

theorem blocked_mk {A B : Raw ι K} : blocked (ofRaw A) (ofRaw B) ↔ A.Blocked B := Iff.rfl

theorem blocked_of_le {a b : T} : a ≤ b → blocked a b :=
  Quotient.inductionOn₂ a b fun _ _ => Raw.Blocked.of_restr

theorem blocked_nat_iff {m n : ℕ} : blocked (m : T) n ↔ m ≤ n :=
  Raw.blocked_diagonal_iff

theorem integral_rep (c : T) :
    ∃ Z : Raw ι K, c = ofRaw Z ∧ ∀ x, ∃ a : 𝓞 K, Z.val x = (a : K) := by
  refine Quotient.inductionOn c fun C => ?_
  obtain ⟨Z, h, hZ⟩ := C.integral_rep
  exact ⟨Z, eq_iff.mpr h, hZ⟩

theorem bounded_blocked : Bounded (S := T) blocked where
  refl a := blocked_of_le le_rfl
  trans := fun {a b c} => Quotient.inductionOn₃ a b c fun _ _ _ => Raw.Blocked.trans
  add := by
    intro a b h c
    obtain ⟨Z, rfl, hZ⟩ := integral_rep c
    revert h
    exact Quotient.inductionOn₂ a b fun _ _ h => Raw.Blocked.plus_right h Z hZ
  mul := by
    intro a b h c
    obtain ⟨Z, rfl, hZ⟩ := integral_rep c
    revert h
    exact Quotient.inductionOn₂ a b fun _ _ h => Raw.Blocked.times_right h Z hZ
  zero a := blocked_of_le (bounded.zero a)
  one h := blocked_of_le (bounded.one h)
  bound a := by
    obtain ⟨n, hn⟩ := bounded.bound a
    exact ⟨n, blocked_of_le hn⟩

theorem exists_modular : ∃ f : T →+* ℝ, MonotoneMap blocked f :=
  bounded_blocked.exists_monotone (fun _ _ h => blocked_nat_iff.mp h)

end Tensor
end
end ZilberPink.Spectrum
