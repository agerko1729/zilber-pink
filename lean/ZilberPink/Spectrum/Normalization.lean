import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import ZilberPink.Spectrum.Grouping

/-!
# Normalizing a monotone multiplicative evaluation

Its value at two determines all positive integer values. When the
exponent is positive and the evaluation is subadditive, taking the
reciprocal power gives an additive evaluation. Compare the binomial
expansions in the semiring and in the reals, allowing a factor of
n + 1 for the number of terms.
-/

namespace ZilberPink.Spectrum
variable {S : Type*} [CommSemiring S] {R : S → S → Prop}

noncomputable def exponent (g : S →*₀ ℝ) : ℝ := Real.log (g 2) / Real.log 2

private theorem le_of_linear_factor {a b C : ℝ} (hb : 0 ≤ b)
    (h : ∀ n : ℕ, a ^ n ≤ (n + C) * b ^ n) : a ≤ b := by
  by_contra! hba
  have ha := hb.trans_lt hba
  have hl := div_nonneg hb ha.le
  have hu := (div_lt_one ha).mpr hba
  have ht := (tendsto_self_mul_const_pow_of_lt_one hl hu).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hl hu).const_mul C)
  have hh (n : ℕ) : 1 ≤ (n : ℝ) * (b / a) ^ n + C * (b / a) ^ n := by
    rw [← add_mul, div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos ha _), one_mul]
    exact h n
  have := ge_of_tendsto' ht hh
  norm_num at this

private theorem dyadic_le {p q : ℕ → ℝ} (hp : Monotone p) (hq : Monotone q)
    (hp' : ∀ a j, p (a ^ j) = p a ^ j) (hq' : ∀ a j, q (a ^ j) = q a ^ j)
    (he : p 2 = q 2) (hq₂ : 0 ≤ q 2) {n : ℕ} (hn : 0 < n) (hqₙ : 0 ≤ q n) : p n ≤ q n := by
  refine le_of_linear_factor (C := q 2) hqₙ fun j => ?_
  let l := Nat.log 2 (n ^ j)
  have hlo : 2 ^ l ≤ n ^ j := Nat.pow_log_le_self _ (pow_ne_zero _ hn.ne')
  have hhi : n ^ j ≤ 2 ^ (l + 1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  calc
    p n ^ j ≤ p 2 ^ (l + 1) := by rw [← hp', ← hp']; exact hp hhi
    _ = q 2 * q (2 ^ l) := by rw [he, pow_succ', hq']
    _ ≤ q 2 * q (n ^ j) := mul_le_mul_of_nonneg_left (hq hlo) hq₂
    _ ≤ (j + q 2) * q n ^ j := by
      rw [hq']
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (pow_nonneg hqₙ _)

variable (h : Bounded R) (g : S →*₀ ℝ) (hm : ∀ a b, R a b → g a ≤ g b)
include h hm

private theorem nonneg (a : S) : 0 ≤ g a := by simpa using hm _ _ (h.zero a)

private theorem one_le_two : 1 ≤ g 2 := by simpa using hm _ _ (h.nat (by decide : 1 ≤ 2))

theorem Bounded.exponent_nonneg : 0 ≤ exponent g :=
  div_nonneg (Real.log_nonneg (one_le_two h g hm)) (Real.log_pos one_lt_two).le

theorem Bounded.nat_value {n : ℕ} (hn : 0 < n) : g n = (n : ℝ) ^ exponent g := by
  let p := fun n : ℕ => g (n : S)
  let q := fun n : ℕ => (n : ℝ) ^ exponent g
  have hp : Monotone p := fun _ _ hl => hm _ _ (h.nat hl)
  have hq : Monotone q := fun _ _ hl =>
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hl) (h.exponent_nonneg g hm)
  have hp' (a j : ℕ) : p (a ^ j) = p a ^ j := by simp [p]
  have hq' (a j : ℕ) : q (a ^ j) = q a ^ j := by
    simp only [q, Nat.cast_pow, Real.rpow_pow_comm (Nat.cast_nonneg a)]
  have he : p 2 = q 2 := by
    simp only [p, q, Nat.cast_ofNat]
    apply Real.log_injOn_pos (zero_lt_one.trans_le (one_le_two h g hm)) (Real.rpow_pos_of_pos two_pos _)
    rw [Real.log_rpow two_pos, exponent, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
  have hq₀ (a) : 0 ≤ q a := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact le_antisymm (dyadic_le hp hq hp' hq' he (hq₀ 2) hn (hq₀ n))
    (dyadic_le hq hp hq' hp' he.symm (nonneg h g hm _) hn (nonneg h g hm _))

theorem Bounded.value_one (he : exponent g = 0) {x : S} (hx : x ≠ 0) : g x = 1 := by
  obtain ⟨n, hn⟩ := h.bound x
  have hu := hm _ _ (h.trans hn (h.nat (Nat.le_succ n)))
  rw [h.nat_value g hm (Nat.succ_pos n), he, Real.rpow_zero] at hu
  exact le_antisymm hu (by simpa using hm _ _ (h.one hx))

omit h hm in
private theorem subadd_sum (hs : ∀ a b, g (a + b) ≤ g a + g b) (t : ℕ → S) (n : ℕ) :
    g (∑ j ∈ Finset.range n, t j) ≤ ∑ j ∈ Finset.range n, g (t j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (hs _ _).trans (add_le_add_left ih _)

omit h hm in
private theorem sum_le_linear {t : ℕ → ℝ} {n : ℕ} {z : ℝ}
    (ht : ∀ j ∈ Finset.range (n+1), t j ≤ z) :
    ∑ j ∈ Finset.range (n+1), t j ≤ (n + 1) * z := by
  simpa [nsmul_eq_mul] using (Finset.range (n+1)).sum_le_card_nsmul t z ht

omit hm in
private theorem additive (hs : ∀ a b, g (a + b) ≤ g a + g b)
    (f : S →*₀ ℝ) (hf : ∀ a b, R a b → f a ≤ f b) (hn : ∀ n : ℕ, f n = n)
    {e : ℝ} (he : 0 < e) (hg : ∀ a, g a = f a ^ e) (x y : S) :
    f (x + y) = f x + f y := by
  let t := fun n j : ℕ => x ^ j * y ^ (n-j) * (n.choose j : S)
  have ht (n : ℕ) : (x + y) ^ n = ∑ j ∈ Finset.range (n+1), t n j := add_pow x y n
  have hu (n : ℕ) : (f x + f y) ^ n = ∑ j ∈ Finset.range (n+1), f (t n j) := by
    simp only [t, map_mul, map_pow, hn, add_pow]
  have h₀ := nonneg h f hf
  have hxy := add_nonneg (h₀ x) (h₀ y)
  apply le_antisymm
  · rw [← Real.rpow_le_rpow_iff (h₀ _) hxy he, ← hg]
    refine le_of_linear_factor (C := 1) (Real.rpow_nonneg hxy _) fun n => ?_
    rw [← map_pow, ht]
    refine (subadd_sum g hs (t n) _).trans (sum_le_linear fun j hj => ?_)
    rw [hg, Real.rpow_pow_comm hxy, hu]
    exact Real.rpow_le_rpow (h₀ _) (Finset.single_le_sum (fun k _ => h₀ (t n k)) hj) he.le
  refine le_of_linear_factor (C := 1) (h₀ _) fun n => ?_
  rw [hu, ← map_pow, ht]
  refine sum_le_linear fun j hj => hf _ _ ?_
  rw [← Finset.add_sum_erase _ _ hj]
  exact h.add_right _ _

/-- At positive exponent the evaluation is a power of a spectral point. -/
theorem Bounded.normalize (hs : ∀ a b, g (a + b) ≤ g a + g b) (he : 0 < exponent g) :
    ∃ f : S →+* ℝ, MonotoneMap R f ∧ ∀ a, g a = f a ^ exponent g := by
  have h₀ := nonneg h g hm
  let f : S →*₀ ℝ :=
    { toFun := fun a => g a ^ (exponent g)⁻¹
      map_zero' := by rw [map_zero, Real.zero_rpow (inv_ne_zero he.ne')]
      map_one' := by rw [map_one, Real.one_rpow]
      map_mul' := fun a b => by rw [map_mul, Real.mul_rpow (h₀ a) (h₀ b)] }
  have hf (a b) (hab : R a b) : f a ≤ f b :=
    Real.rpow_le_rpow (h₀ a) (hm _ _ hab) (inv_nonneg.mpr he.le)
  have hn (n : ℕ) : f n = n := by
    rcases n.eq_zero_or_pos with rfl | hp
    · simp
    change g n ^ (exponent g)⁻¹ = (n : ℝ)
    rw [h.nat_value g hm hp, Real.rpow_rpow_inv (Nat.cast_nonneg _) he.ne']
  have hg (a) : g a = f a ^ exponent g := (Real.rpow_inv_rpow (h₀ a) he.ne').symm
  let F : S →+* ℝ := { f with map_add' := additive h g hs f hf hn he hg }
  exact ⟨F, hf, hg⟩

end ZilberPink.Spectrum

/-!
## Normalization on a list of sites

The image of the placement determines the common logarithmic scale
for all tensors on the list, even when sites repeat. These formulas
use the real logarithm, whose value at zero in Lean is zero.
-/

namespace ZilberPink.Spectrum
noncomputable section

private theorem normalize_log {S : Type*} [CommSemiring S] {R : S → S → Prop}
    (h : Bounded R) (hex : ∃ f : S →+* ℝ, MonotoneMap R f)
    (g : S →*₀ ℝ) (hm : ∀ a b, R a b → g a ≤ g b) (hs : ∀ a b, g (a+b) ≤ g a + g b) :
    ∃ f : S →+* ℝ, MonotoneMap R f ∧ ∀ x, Real.log (g x) = exponent g * Real.log (f x) := by
  rcases (h.exponent_nonneg g hm).eq_or_lt with he | he
  · obtain ⟨f, hf⟩ := hex
    refine ⟨f, hf, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    rw [h.value_one g hm he.symm hx, ← he, Real.log_one, zero_mul]
  obtain ⟨f, hf, hval⟩ := h.normalize g hm hs he
  refine ⟨f, hf, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hp : 0 < f x := zero_lt_one.trans_le (by simpa using hf _ _ (h.one hx))
  rw [hval, Real.log_rpow hp]

namespace Tensor
variable {ι τ : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  [Field K] (φ : ι → τ) (f : Tensor τ K →+* ℝ)

private def placed [Nonempty ι] : Tensor ι K →*₀ ℝ := f.toMonoidWithZeroHom.comp (placement φ)

private theorem exponent_placed [Nonempty ι] :
    exponent (placed φ f) = width f (Finset.univ.image φ) := by
  change Real.log (f (ofRaw (Raw.merge φ (Raw.diagonal 2)))) / Real.log 2 = _
  rw [eq_iff.mpr (Raw.merge_shared φ)]
  rfl

private theorem placed_subadd [Nonempty ι] (hf : MonotoneMap (· ≤ ·) f) (x y : Tensor ι K) :
    placed φ f (x + y) ≤ placed φ f x + placed φ f y :=
  (hf _ _ (place_add_le φ x y)).trans_eq (f.map_add _ _)

theorem place_nat [Nonempty ι] (hf : MonotoneMap (· ≤ ·) f) {n : ℕ} (hn : 0 < n) :
    Real.log (f (place φ n)) = width f (Finset.univ.image φ) * Real.log n := by
  have h := bounded.nat_value (placed φ f) (fun _ _ hx => hf _ _ (place_mono φ hx)) hn
  change Real.log (placed φ f n) = _
  rw [h, exponent_placed, Real.log_rpow (Nat.cast_pos.mpr hn)]

theorem normalize_placement [Nontrivial ι] (hf : MonotoneMap (· ≤ ·) f) :
    ∃ g : Tensor ι K →+* ℝ, MonotoneMap (· ≤ ·) g ∧
      ∀ x, Real.log (f (place φ x)) = width f (Finset.univ.image φ) * Real.log (g x) := by
  rw [← exponent_placed φ f]
  exact normalize_log bounded exists_monotone (placed φ f)
    (fun _ _ hx => hf _ _ (place_mono φ hx)) (placed_subadd φ f hf)

theorem normalize_modular_placement [Nontrivial ι] [Nontrivial τ] [NumberField K]
    (hf : MonotoneMap blocked f) :
    ∃ g : Tensor ι K →+* ℝ, MonotoneMap blocked g ∧
      ∀ x, Real.log (f (place φ x)) = width f (Finset.univ.image φ) * Real.log (g x) := by
  rw [← exponent_placed φ f]
  exact normalize_log bounded_blocked exists_modular (placed φ f)
    (fun _ _ hx => hf _ _ (place_blocked φ hx))
    (placed_subadd φ f (fun _ _ hx => hf _ _ (blocked_of_le hx)))

end Tensor
end
end ZilberPink.Spectrum
