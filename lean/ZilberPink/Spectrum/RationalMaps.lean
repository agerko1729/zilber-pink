import ZilberPink.Spectrum.Accuracy
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Modular comparison over the rationals

Each local matrix is integral. The dyadic bound controls its size
and both the size and denominator of the scalar for its term.
-/

namespace ZilberPink.Spectrum.Raw
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Modular (A B : Raw ι ℚ) : Prop :=
  ∀ u : ℝ, 1 < u → ∀ w : ℕ, ∃ e N : ℕ, ∀ n ≥ N,
    ∃ (r : ℕ) (a : Fin r → ℚ) (L : Fin r → Maps A B n), (r:ℝ) ≤ u^n ∧
      (∀ j, DyadicBound e n (a j)) ∧ (∀ j i x y, DyadicBound e n (L j i x y : ℚ)) ∧
      ∀ x, Accurate w n ((A.power n).val x - output a L x)

end
end ZilberPink.Spectrum.Raw

/-!
## Modular comparison by direct copies

A common label on every leg indexes the copies of the input
power. On a nonempty set of legs a scalar coefficient can be
absorbed into a single matrix. Conversely, clearing the common
dyadic denominator in all matrices costs one scalar per copy.
-/

namespace ZilberPink.Spectrum.Raw
open private eval_left from ZilberPink.Spectrum.Restriction
open scoped NumberField
noncomputable section

private theorem norm_rat_bound (x y : ℚ) :
    (∀ σ : ℚ →+* ℂ, ‖σ x‖ ≤ (y : ℝ)) ↔ |x| ≤ y := by
  have ht (σ : ℚ →+* ℂ) : ‖σ x‖ ≤ (y : ℝ) ↔ |x| ≤ y := by
    rw [eq_ratCast, Complex.norm_ratCast, ← Rat.cast_abs, Rat.cast_le]
  exact ⟨fun h => (ht _).mp (h (Rat.castHom ℂ)), fun h σ => (ht σ).mpr h⟩

theorem accurate_rat (w n : ℕ) (x : ℚ) :
    Accurate w n x ↔ ∃ z : ℤ, |x - 2^(w*n) * (z : ℚ)| ≤ ((2:ℚ)^(w*n))⁻¹ := by
  have hh : ((2:ℝ)^(w*n))⁻¹ = ((((2:ℚ)^(w*n))⁻¹:ℚ) : ℝ) := by simp
  simp only [Accurate, hh, norm_rat_bound]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨Rat.ringOfIntegersEquiv a, ?_⟩
    rwa [Rat.ringOfIntegersEquiv_apply_coe]
  rintro ⟨z, hz⟩
  refine ⟨z, ?_⟩
  change |x - 2^(w*n) * (algebraMap (𝓞 ℚ) ℚ) (z : 𝓞 ℚ)| ≤ _
  rwa [map_intCast]

theorem dyadicBound_rat (e n : ℕ) (x : ℚ) :
    DyadicBound e n x ↔ ∃ z : ℤ, 2^(e*n) * x = (z : ℚ) ∧ |x| ≤ 2^(e*n) := by
  have hh : (2:ℝ)^(e*n) = ((2^(e*n):ℚ) : ℝ) := by norm_cast
  simp only [DyadicBound, hh, norm_rat_bound]
  constructor
  · rintro ⟨⟨a, ha⟩, hb⟩
    exact ⟨Rat.ringOfIntegersEquiv a, ha.trans (Rat.ringOfIntegersEquiv_apply_coe a).symm, hb⟩
  rintro ⟨z, hz, hb⟩
  exact ⟨⟨z, hz.trans (map_intCast (algebraMap (𝓞 ℚ) ℚ) z).symm⟩, hb⟩

theorem dyadicBound_height (e n : ℕ) (x : ℚ) :
    DyadicBound e n x ↔ (∃ k ≤ e*n, x.den = 2^k) ∧ |x| ≤ 2^(e*n) := by
  rw [dyadicBound_rat, ← Nat.dvd_prime_pow Nat.prime_two]
  constructor
  · rintro ⟨z, hz, hx⟩
    refine ⟨?_, hx⟩
    have he : x = Rat.divInt z (2^(e*n)) := by
      rw [Rat.divInt_eq_div, Int.cast_pow, Int.cast_ofNat, eq_div_iff (by positivity), mul_comm]
      exact hz
    have hd := Rat.den_dvd z (2^(e*n))
    rw [← he] at hd
    exact_mod_cast hd
  rintro ⟨⟨k, hk⟩, hx⟩
  refine ⟨k*x.num, ?_, hx⟩
  have he : (2 : ℚ)^(e*n) = x.den * (k : ℚ) := by exact_mod_cast hk
  rw [he, mul_comm (x.den : ℚ), mul_assoc, Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Raw ι ℚ}

def ModularCopies (A B : Raw ι ℚ) : Prop :=
  ∀ u : ℝ, 1 < u → ∀ w : ℕ, ∃ e N : ℕ, ∀ n ≥ N,
    ∃ (r : ℕ) (M : ∀ i, (A.power n).site i → Fin r × (B.power n).site i → ℚ),
      (r:ℝ) ≤ u^n ∧ (∀ i x y, DyadicBound e n (M i x y)) ∧
      ∀ x, Accurate w n ((A.power n).val x - ((diagonal r).times (B.power n)).eval (fun i => M i (x i)))

private theorem eval_copies (B : Raw ι ℚ) {r : ℕ} (l : ∀ i, Fin r × B.site i → ℚ) :
    ((diagonal r).times B).eval l = ∑ j, B.eval (fun i t => l i (j, t)) := by
  classical
  rw [eval_left]
  change ∑ y : ι → Fin r, (∑ j, if (fun _ => j) = y then (1 : ℚ) else 0) *
    B.eval (fun i t => l i (y i, t)) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

theorem Modular.to_copies [Nonempty ι] (h : A.Modular B) : A.ModularCopies B := by
  intro u hu w
  obtain ⟨e, N, hN⟩ := h u hu w
  refine ⟨e+e, N, fun n hn => ?_⟩
  obtain ⟨r, a, L, hr, ha, hL, hx⟩ := hN n hn
  let p := Classical.arbitrary ι
  let M (i : ι) (x : (A.power n).site i) (y : Fin r × (B.power n).site i) :=
    (if i = p then a y.1 else 1) * (L y.1 i x y.2 : ℚ)
  refine ⟨r, M, hr, ?_, fun x => ?_⟩
  · intro i x y
    unfold M
    split
    · exact (ha y.1).mul (hL y.1 i x y.2)
    rw [one_mul]
    exact (hL y.1 i x y.2).weaken (Nat.mul_le_mul_right n (Nat.le_add_right e e))
  rw [eval_copies]
  have he (j : Fin r) : (B.power n).eval (fun i t => M i (x i) (j, t)) = a j * response (L j) x := by
    simp only [M, response, eval, Finset.prod_mul_distrib, mul_assoc, Finset.mul_sum]
    simp
  simp_rw [he]
  exact hx x

theorem Modular.of_copies (h : A.ModularCopies B) : A.Modular B := by
  intro u hu w
  obtain ⟨e, N, hN⟩ := h u hu w
  let b := e * Fintype.card ι
  refine ⟨max b (e+e), N, fun n hn => ?_⟩
  obtain ⟨r, M, hr, hM, hx⟩ := hN n hn
  let Q := (2:ℚ)^(e*n)
  let c := ((2:ℚ)^(b*n))⁻¹
  have he : Q ^ Fintype.card ι = (2:ℚ)^(b*n) := by
    unfold b Q
    rw [← pow_mul, mul_right_comm e]
  have hc : DyadicBound b n c := by
    apply (dyadicBound_rat ..).mpr
    have hb : 1 ≤ (2:ℚ)^(b*n) := one_le_pow₀ (by norm_num)
    refine ⟨1, by simp [c], ?_⟩
    rw [abs_of_nonneg (show 0 ≤ c by unfold c; positivity)]
    exact (inv_le_one_of_one_le₀ hb).trans hb
  have hQ : DyadicBound e n Q := by
    apply (dyadicBound_rat ..).mpr
    refine ⟨2^(e*n)*2^(e*n), by simp [Q], ?_⟩
    rw [abs_of_nonneg (show 0 ≤ Q by unfold Q; positivity)]
  let L : Fin r → Maps A B n := fun j i x y => (hM i x (j, y)).1.choose
  have hL j i x y : (L j i x y : ℚ) = Q * M i x (j, y) := (hM i x (j, y)).1.choose_spec.symm
  refine ⟨r, fun _ => c, L, hr, fun _ => hc.weaken (Nat.mul_le_mul_right n (le_max_left ..)), ?_, fun x => ?_⟩
  · intro j i x y
    rw [hL]
    exact (hQ.mul (hM i x (j, y))).weaken (Nat.mul_le_mul_right n (le_max_right ..))
  have hy (j : Fin r) : c * response (L j) x = (B.power n).eval (fun i t => M i (x i) (j, t)) := by
    simp only [response, eval, hL, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, he,
      mul_assoc, ← Finset.mul_sum]
    simp [c]
  simp only [output, hy]
  have ht := hx x
  rwa [eval_copies] at ht

theorem modular_iff_copies [Nonempty ι] : A.Modular B ↔ A.ModularCopies B :=
  ⟨Modular.to_copies, Modular.of_copies⟩

end
end ZilberPink.Spectrum.Raw

/-!
## Extension of rational tensor entries

The label sets are unchanged. Extending rational matrices preserves
local restrictions and induces a homomorphism of tensor semirings.
-/

namespace ZilberPink.Spectrum
noncomputable section
variable {ι : Type} (K : Type*) [Field K] [CharZero K]

namespace Raw

def extend (A : Raw ι ℚ) : Raw ι K := ⟨A.site, fun x => (A.val x : K)⟩

theorem extend_power_val (A : Raw ι ℚ) (n : ℕ) (x : (A.power n).Index) :
    ((A.extend K).power n).val x = ((A.power n).val x : K) := by
  change ∏ j, (Rat.castHom K) (A.val (fun i => x i j)) =
    (Rat.castHom K) (∏ j, A.val (fun i => x i j))
  rw [map_prod]

variable [Fintype ι] [DecidableEq ι]

theorem Restr.extend {A B : Raw ι ℚ} (h : A.Restr B) : (A.extend K).Restr (B.extend K) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨fun i x y => (M i x y : K), fun x => ?_⟩
  change (Rat.castHom K) (A.val x) = _
  rw [hM, map_sum]
  simp only [map_mul, map_prod]
  rfl

theorem extend_plus (A B : Raw ι ℚ) :
    ((A.plus B).extend K).Same ((A.extend K).plus (B.extend K)) := by
  classical
  refine same_of_val (fun _ => Equiv.refl _) fun x => ?_
  change (Rat.castHom K) ((A.plus B).val x) = ((A.extend K).plus (B.extend K)).val x
  simp only [plus, map_add, map_sum, apply_ite (Rat.castHom K), map_zero]
  rfl

theorem extend_times (A B : Raw ι ℚ) :
    ((A.times B).extend K).Same ((A.extend K).times (B.extend K)) := by
  refine same_of_val (fun _ => Equiv.refl _) fun x => ?_
  exact Rat.cast_mul _ _

end Raw

namespace Tensor
variable [Fintype ι] [DecidableEq ι]

def extend : Tensor ι ℚ →+* Tensor ι K where
  toFun := Quotient.map (Raw.extend K) fun _ _ h => ⟨h.1.extend K, h.2.extend K⟩
  map_add' a b := Quotient.inductionOn₂ a b fun A B => eq_iff.mpr (Raw.extend_plus K A B)
  map_mul' a b := Quotient.inductionOn₂ a b fun A B => eq_iff.mpr (Raw.extend_times K A B)
  map_zero' := eq_iff.mpr (Raw.same_of_val (fun _ => Equiv.refl Empty) fun _ => Rat.cast_zero)
  map_one' := eq_iff.mpr (Raw.same_of_val (fun _ => Equiv.refl Unit) fun _ => Rat.cast_one)

theorem extend_mk (A : Raw ι ℚ) : extend K (ofRaw A) = ofRaw (A.extend K) := rfl

theorem extend_mono : Monotone (extend (ι := ι) K) :=
  fun a b => Quotient.inductionOn₂ a b fun _ _ => Raw.Restr.extend K

end Tensor
end
end ZilberPink.Spectrum

/-!
## Rational projection of a local tensor image

Expand each local matrix in integral basis vectors and rational
coordinates. Each choice of one vector per leg gives a rational
local image, weighted by the projection of the vector product.
-/

namespace ZilberPink.Spectrum.Raw
open scoped NumberField
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [NumberField K]

theorem project_eval (split : K →ₗ[ℚ] ℚ) {d : ℕ} (vec : Fin d → 𝓞 K)
    (coord : Fin d → K →ₗ[ℚ] ℚ) (decomp : ∀ x : K, x = ∑ i, (coord i x : K) * (vec i : K))
    (B : Raw ι ℚ) {n : ℕ} (a : K) (M : ∀ i, (B.power n).site i → K) :
    split (a * ((B.extend K).power n).eval M) =
      ∑ t : ι → Fin d, split (a * ∏ i, (vec (t i) : K)) *
        (B.power n).eval (fun i x => coord (t i) (M i x)) := by
  let v (t : ι → Fin d) := ∏ i, (vec (t i) : K)
  let q (t : ι → Fin d) (y : (B.power n).Index) := ∏ i, coord (t i) (M i (y i))
  have hexp (y : (B.power n).Index) : ∏ i, M i (y i) = ∑ t, (q t y : K) * v t := by
    trans ∏ i, ∑ j, (coord j (M i (y i)) : K) * (vec j : K)
    · exact Finset.prod_congr rfl fun i _ => decomp _
    simp only [Fintype.prod_sum, Finset.prod_mul_distrib, q, v, Rat.cast_prod]
  have hsplit (u : K) (b : ℚ) : split (u * (b : K)) = split u * b := by
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  change split (a * ∑ y : (B.power n).Index, (∏ i, M i (y i)) * ((B.extend K).power n).val y) =
    ∑ t, split (a * v t) * ∑ y, q t y * (B.power n).val y
  simp only [extend_power_val, hexp, Finset.sum_mul, Finset.mul_sum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← hsplit, Rat.cast_mul]
  congr 1
  ring

end
end ZilberPink.Spectrum.Raw
