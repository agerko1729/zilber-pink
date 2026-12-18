import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Coprime
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Reading the differing digit (§2.2, Lemma 2.2)

We derive the conditional Shannon entropy lower bound from the explicit
scalar reading and the conditional uniformity of the unread digits. We
bound each conditional atom directly. This part of the manuscript's
argument needs no entropy inequalities for the thermal states.
-/

namespace ZilberPink.Entropy

noncomputable section

/-- The carry is Euclidean integer division, including when `c` is negative. -/
def carry (c z : ℤ) {t : ℕ} (j : Fin (2 ^ t)) : ℤ :=
  (z + c * (j.val : ℤ)) / 2 ^ t

def reading (s : ℕ) (u c z : ℤ) {t : ℕ} (j : Fin (2 ^ t)) : ZMod (2 ^ s) :=
  (u : ZMod (2 ^ s)) * (j.val : ZMod (2 ^ s)) + (carry c z j : ZMod (2 ^ s))

theorem reading_eq_upper_digits (s : ℕ) (u c z : ℤ) {t : ℕ} (j : Fin (2 ^ t)) :
    reading s u c z j =
      (((z + (c + 2 ^ t * u) * (j.val : ℤ)) / 2 ^ t : ℤ) : ZMod (2 ^ s)) := by
  have h : z + (c + 2 ^ t * u) * (j.val : ℤ) =
      z + c * (j.val : ℤ) + (u * (j.val : ℤ)) * 2 ^ t := by ring
  rw [h, Int.add_mul_ediv_right _ _ (by positivity)]
  simp only [reading, carry, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_comm]

theorem odd_unit {u : ℤ} (hu : Odd u) (s : ℕ) : IsUnit (u : ZMod (2 ^ s)) := by
  obtain ⟨k, hk⟩ := hu
  have hc : IsCoprime (2 : ℤ) u := ⟨-k, 1, by rw [hk]; ring⟩
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow, Nat.cast_ofNat]
  exact hc.pow_left

theorem carry_bounds {c z : ℤ} {t : ℕ} (hz : 0 ≤ z ∧ z < 2 ^ t) (j : Fin (2 ^ t)) :
    min 0 c ≤ carry c z j ∧ carry c z j ≤ max 0 c := by
  have ht : (0 : ℤ) < 2 ^ t := by positivity
  have hj : (j.val : ℤ) ≤ 2 ^ t := by exact_mod_cast j.isLt.le
  have hj₀ : (0 : ℤ) ≤ j.val := by positivity
  unfold carry
  rw [Int.le_ediv_iff_mul_le ht, Int.ediv_le_iff_le_mul ht]
  rcases le_total 0 c with hc | hc
  · rw [min_eq_left hc, max_eq_right hc, zero_mul]
    have hi := mul_le_mul_of_nonneg_left hj hc
    have lo := mul_nonneg hc hj₀
    omega
  · rw [min_eq_right hc, max_eq_left hc, zero_mul]
    have lo := mul_le_mul_of_nonpos_left hj hc
    have hi := mul_nonpos_of_nonpos_of_nonneg hc hj₀
    omega

/-- Number of unread strings producing a particular output. -/
def fiber {Y : Type*} {N : ℕ} (f : Fin N → Y) (y : Y) : ℕ :=
  Nat.card {j // f j = y}

theorem fiber_pos {Y : Type*} {N : ℕ} (f : Fin N → Y) (j : Fin N) :
    0 < fiber f (f j) := by
  haveI : Nonempty {i // f i = f j} := ⟨⟨j, rfl⟩⟩
  exact Nat.card_pos

/-- If the output determines the displayed upper digits, its fibers obey
the same bound. Within a fiber the carry and the quotient by `2^s`
determine the unread string, because `u` is a unit modulo `2^s`. -/
theorem reading_fiber {Y : Type*} {s t : ℕ} (hst : s ≤ t) {u c z : ℤ} (hu : Odd u)
    (hz : 0 ≤ z ∧ z < 2 ^ t) (f : Fin (2 ^ t) → Y)
    (hread : ∀ i j, f i = f j → reading s u c z i = reading s u c z j) (y : Y) :
    fiber f y ≤ (c.natAbs + 2) * 2 ^ (t - s) := by
  let code (j : Fin (2 ^ t)) : Fin (c.natAbs + 2) × Fin (2 ^ (t - s)) :=
    (⟨(carry c z j - min 0 c).toNat, by have := carry_bounds (c := c) hz j; omega⟩,
     ⟨j.val / 2 ^ s, by
       apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
       rw [← pow_add, Nat.sub_add_cancel hst]
       exact j.isLt⟩)
  have hinj : Function.Injective (fun j : {j // f j = y} => code j.val) := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ he
    have hq : i.val / 2 ^ s = j.val / 2 ^ s := congrArg (fun a => a.2.val) he
    have hc : (carry c z i - min 0 c).toNat = (carry c z j - min 0 c).toNat :=
      congrArg (fun a => a.1.val) he
    have h₁ := carry_bounds (c := c) hz i
    have h₂ := carry_bounds (c := c) hz j
    have hc' : carry c z i = carry c z j := by omega
    have hr := hread i j (hi.trans hj.symm)
    rw [reading, reading, hc'] at hr
    have hmod := congrArg ZMod.val ((odd_unit hu s).mul_left_cancel (add_right_cancel hr))
    simp only [ZMod.val_natCast] at hmod
    apply Subtype.ext
    apply Fin.ext
    change i.val = j.val
    rw [← Nat.mod_add_div i.val (2 ^ s), hmod, hq, Nat.mod_add_div]
  simpa only [fiber, Nat.card_prod, Nat.card_fin] using Nat.card_le_card_of_injective _ hinj

/-! ## Conditional entropy over a finite family of uniform strings -/

section Conditional

variable {B E Y : Type*} [Fintype B] {N : ℕ}
  (p : B → ℝ) (e : B → E) (f : B → Fin N → Y)

/-- The backgrounds compatible with a given reading of the conditioning data. -/
def backgrounds (a : E) : Finset B := by
  classical exact Finset.univ.filter (fun b => e b = a)

/-- Conditional probability of `y` given `e = a` in the finite experiment
that chooses `b` with probability `p b` and then a uniform string in `Fin N`.
Each summand in the numerator counts strings giving output `y`. -/
def atom (a : E) (y : Y) : ℝ :=
  (∑ b ∈ backgrounds e a, p b * fiber (f b) y) /
    ((∑ b ∈ backgrounds e a, p b) * N)

/-- Conditional Shannon entropy in natural units, written as the expectation
of minus the log conditional probability of the observed output. The
conditioning variable `e b` may forget part of the background. -/
def conditionalEntropy : ℝ :=
  ∑ b, p b * ((∑ j, - Real.log (atom p e f (e b) (f b j))) / N)

/-- Uniform fiber bounds survive mixing the backgrounds with the same
conditioning data. The observed atom has positive mass whenever `p b > 0`. -/
theorem atom_bounds (hp : ∀ b, 0 ≤ p b) {C : ℕ} (hf : ∀ b y, fiber (f b) y ≤ C)
    {b : B} (hb : 0 < p b) (j : Fin N) :
    0 < atom p e f (e b) (f b j) ∧ atom p e f (e b) (f b j) ≤ (C : ℝ) / N := by
  classical
  let S := backgrounds e (e b)
  have hmem : b ∈ S := by simp [S, backgrounds]
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from Nat.zero_lt_of_lt j.isLt)
  have hs : 0 < ∑ x ∈ S, p x :=
    lt_of_lt_of_le hb (Finset.single_le_sum (fun x _ => hp x) hmem)
  have hh : 0 < ∑ x ∈ S, p x * (fiber (f x) (f b j) : ℝ) := by
    have hi : 0 < p b * (fiber (f b) (f b j) : ℝ) :=
      mul_pos hb (Nat.cast_pos.mpr (fiber_pos (f b) j))
    refine lt_of_lt_of_le hi (Finset.single_le_sum
      (f := fun x => p x * (fiber (f x) (f b j) : ℝ)) ?_ hmem)
    intro x _
    exact mul_nonneg (hp x) (Nat.cast_nonneg _)
  refine ⟨div_pos hh (mul_pos hs hn), ?_⟩
  calc
    _ ≤ (∑ x ∈ S, p x * (C : ℝ)) / ((∑ x ∈ S, p x) * N) := by
      apply div_le_div_of_nonneg_right _ (mul_pos hs hn).le
      exact Finset.sum_le_sum (fun x _ =>
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hf x _)) (hp x))
    _ = _ := by rw [← Finset.sum_mul, mul_div_mul_left _ _ hs.ne']

theorem conditionalEntropy_lower (hp : ∀ b, 0 ≤ p b) (hp₁ : ∑ b, p b = 1)
    (hn : 0 < N) {C : ℕ} (hf : ∀ b y, fiber (f b) y ≤ C) :
    - Real.log ((C : ℝ) / N) ≤ conditionalEntropy p e f := by
  have hn' : (0 : ℝ) < N := Nat.cast_pos.mpr hn
  calc
    _ = ∑ b, p b * (- Real.log ((C : ℝ) / N)) := by rw [← Finset.sum_mul, hp₁, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro b _
      by_cases hb : p b = 0
      · rw [hb, zero_mul, zero_mul]
      · apply mul_le_mul_of_nonneg_left _ (hp b)
        apply (le_div_iff₀ hn').mpr
        have hs : (∑ _ : Fin N, - Real.log ((C : ℝ) / N)) ≤
            ∑ j, - Real.log (atom p e f (e b) (f b j)) := by
          apply Finset.sum_le_sum
          intro j _
          obtain ⟨hpos, hbound⟩ := atom_bounds p e f hp hf (lt_of_le_of_ne' (hp b) hb) j
          exact neg_le_neg (Real.log_le_log hpos hbound)
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_comm] using hs

/-- The differing-digit entropy lower bound in Lemma 2.2. Here `B` indexes
the finer conditioning data `F₀`, and `e` gives the coarser reading `E`.
A coordinate of the transformed reading `f` gives the stated scalar
formula up to a translation fixed by the background. This identity and
the uniform law of the unread digits are the experimental inputs. -/
theorem differing_digit_entropy {s t : ℕ} (hst : s ≤ t) {u c : ℤ} (hu : Odd u)
    (hp : ∀ b, 0 ≤ p b) (hp₁ : ∑ b, p b = 1)
    (z : B → ℤ) (hz : ∀ b, 0 ≤ z b ∧ z b < 2 ^ t)
    (f : B → Fin (2 ^ t) → Y) (coordinate : B → Y → ZMod (2 ^ s))
    (shift : B → ZMod (2 ^ s))
    (hread : ∀ b j, coordinate b (f b j) = shift b + reading s u c (z b) j) :
    (s : ℝ) * Real.log 2 - Real.log (|(c : ℝ)| + 2) ≤ conditionalEntropy p e f := by
  have hf (b : B) (y : Y) : fiber (f b) y ≤ (c.natAbs + 2) * 2 ^ (t - s) := by
    apply reading_fiber hst hu (hz b)
    intro i j he
    apply add_left_cancel (a := shift b)
    rw [← hread, ← hread, he]
  have h := conditionalEntropy_lower p e f hp hp₁ (by positivity) hf
  refine le_trans (le_of_eq ?_) h
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_natAbs, Int.cast_abs]
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Nat.cast_sub hst]
  ring

end Conditional

open Filter Topology

/-- Numerical consequence of the transport estimate along a convergent
filter or ultrafilter. `hlower` is supplied by `differing_digit_entropy`
when the experiment has the stated reading. The existence of limits and
the two-sided estimate on the rectangle distance remain external inputs. -/
theorem vanishing_ratio {I : Type*} (l : Filter I) [l.NeBot]
    (r : I → ℝ) (s : I → ℕ) (entropy : I → ℝ) (c : ℤ) (ℓ h D d : ℝ)
    (hr : Tendsto r l atTop) (hs : Tendsto (fun i => (s i : ℝ) / r i) l (𝓝 ℓ))
    (hh : Tendsto (fun i => entropy i / r i) l (𝓝 h))
    (hlower : ∀ᶠ i in l, (s i : ℝ) * Real.log 2 - Real.log (|(c : ℝ)| + 2) ≤ entropy i)
    (hd : 0 < d) (hleft : 2 * h ≤ D)
    (hright : D ≤ 4 * (d * ℓ * Real.log 2) / (4 * d)) : ℓ = 0 := by
  have hpos := hr.eventually (eventually_gt_atTop 0)
  have hnonneg : 0 ≤ ℓ := le_of_tendsto_of_tendsto tendsto_const_nhds hs
    (hpos.mono fun i hi => div_nonneg (Nat.cast_nonneg _) hi.le)
  have hsmall : Tendsto (fun i => Real.log (|(c : ℝ)| + 2) / r i) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hr
  have hlow : ℓ * Real.log 2 - 0 ≤ h := by
    apply le_of_tendsto_of_tendsto ((hs.mul_const (Real.log 2)).sub hsmall) hh
    refine (hpos.and hlower).mono ?_
    rintro i ⟨hi, ha⟩
    simpa only [sub_div, div_mul_eq_mul_div] using div_le_div_of_nonneg_right ha hi.le
  have heq : 4 * (d * ℓ * Real.log 2) / (4 * d) = ℓ * Real.log 2 := by
    rw [show 4 * (d * ℓ * Real.log 2) = (ℓ * Real.log 2) * (4 * d) by ring,
      mul_div_cancel_right₀ _ (by positivity)]
  rw [heq] at hright
  have hle : ℓ * Real.log 2 ≤ 0 := by linarith only [hlow, hleft, hright]
  exact le_antisymm (nonpos_of_mul_nonpos_left hle (Real.log_pos (by norm_num))) hnonneg

end
end ZilberPink.Entropy
