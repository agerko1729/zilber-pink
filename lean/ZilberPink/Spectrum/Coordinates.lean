import Mathlib.NumberTheory.NumberField.House
import ZilberPink.Spectrum.Accuracy

/-!
# Rational coordinates preserving integrality

In an integral basis, a diagonal entry of the multiplication matrix
gives a rational linear functional taking 1 to 1. Both this functional
and the ordinary basis coordinates preserve integers.
-/

namespace ZilberPink.Spectrum
open scoped NumberField
noncomputable section
variable (K : Type*) [Field K] [NumberField K]

structure IntegerCoordinates where
  d : ℕ
  vec : Fin d → 𝓞 K
  coord : Fin d → K →ₗ[ℚ] ℚ
  split : K →ₗ[ℚ] ℚ
  decomp : ∀ x : K, x = ∑ i, (coord i x : K) * (vec i : K)
  coord_integral : ∀ i (x : 𝓞 K), ∃ z : ℤ, coord i (x : K) = z
  split_integral : ∀ x : 𝓞 K, ∃ z : ℤ, split (x : K) = z
  split_one : split 1 = 1

def IntegerCoordinates.standard : IntegerCoordinates K := by
  classical
  let I := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let b := NumberField.integralBasis K
  let v := NumberField.RingOfIntegers.basis K
  let e := (Fintype.equivFin I).symm
  let j := Classical.choice b.index_nonempty
  have hb (i : I) : b i = (v i : K) := NumberField.integralBasis_apply K i
  have hc (i : I) (x : 𝓞 K) : ∃ z : ℤ, b.coord i (x : K) = z :=
    ⟨v.repr x i, NumberField.integralBasis_repr_apply K x i⟩
  refine ⟨Fintype.card I, fun i => v (e i), fun i => b.coord (e i),
    (b.coord j).comp (LinearMap.mulLeft ℚ (b j)), ?_, fun i x => hc _ x, ?_, ?_⟩
  · intro x
    refine (b.sum_repr x).symm.trans ?_
    rw [← e.sum_comp]
    simp only [Algebra.smul_def, eq_ratCast, hb, Module.Basis.coord_apply]
  · intro x
    change ∃ z : ℤ, b.coord j (b j * (x : K)) = z
    rw [hb]
    exact hc j (v j * x)
  change b.coord j (b j * 1) = 1
  simp

variable {K}

/-- Trace duality bounds every rational functional using all conjugates. -/
theorem linear_house_bound (ℓ : K →ₗ[ℚ] ℚ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : K, |(ℓ x : ℝ)| ≤ C * NumberField.house x := by
  classical
  let D := (Algebra.traceForm ℚ K).toDual (traceForm_nondegenerate ℚ K)
  let y := D.symm ℓ
  have ht (x : K) : ℓ x = Algebra.trace ℚ K (y * x) :=
    (LinearMap.congr_fun (D.apply_symm_apply ℓ) x).symm
  refine ⟨∑ σ : K →ₐ[ℚ] ℂ, ‖σ y‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _), fun x => ?_⟩
  rw [ht, ← Complex.norm_ratCast, ← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (NumberField.norm_embedding_le_house x σ.toRingHom) (norm_nonneg _)

end
end ZilberPink.Spectrum

/-!
## Projecting dyadic estimates to the rationals

An integer-preserving rational functional takes integral errors
to integral errors. A fixed extra exponent absorbs its norm at
all positive lengths.
-/

namespace ZilberPink.Spectrum
open scoped NumberField
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (ℓ : K →ₗ[ℚ] ℚ)

private theorem scale_two (k : ℕ) (x : K) : ℓ (2 ^ k * x) = 2 ^ k * ℓ x := by
  simpa only [Algebra.smul_def, map_pow, map_ofNat] using ℓ.map_smul (2 ^ k : ℚ) x

private theorem scaled_projection :
    ∃ l : ℕ, ∀ {n : ℕ}, 0 < n → ∀ {z : K} {t : ℝ}, 0 ≤ t →
      (∀ σ : K →+* ℂ, ‖σ z‖ ≤ t) → ∀ σ : ℚ →+* ℂ, ‖σ (ℓ z)‖ ≤ 2 ^ (l*n) * t := by
  obtain ⟨C, hC, h⟩ := linear_house_bound ℓ
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt C (show (1 : ℝ) < 2 by norm_num)
  refine ⟨l, fun {n} hn {z t} ht hz σ => ?_⟩
  have hb : NumberField.house z ≤ t := (pi_norm_le_iff_of_nonneg ht).mpr hz
  have hL : C ≤ (2 : ℝ) ^ (l*n) :=
    hl.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right l hn))
  rw [eq_ratCast, Complex.norm_ratCast]
  exact (h z).trans ((mul_le_mul_of_nonneg_left hb hC).trans (mul_le_mul_of_nonneg_right hL ht))

variable (hi : ∀ x : 𝓞 K, ∃ z : ℤ, ℓ (x : K) = z)
include hi

theorem project_dyadic (e : ℕ) :
    ∃ E, ∀ {n}, 0 < n → ∀ {z : K}, Raw.DyadicBound e n z → Raw.DyadicBound E n (ℓ z) := by
  obtain ⟨l, hl⟩ := scaled_projection ℓ
  refine ⟨l+e, fun {n} hn {z} hz => ?_⟩
  obtain ⟨a, ha⟩ := hz.1
  obtain ⟨k, hk⟩ := hi a
  refine ⟨⟨2 ^ (l*n) * (k : 𝓞 ℚ), ?_⟩, fun σ => ?_⟩
  · change _ = (algebraMap (𝓞 ℚ) ℚ) _
    rw [map_mul, map_pow, map_ofNat, map_intCast, add_mul, pow_add, mul_assoc, ← scale_two, ha, hk]
  rw [add_mul, pow_add]
  exact hl hn (by positivity) hz.2 σ

theorem project_accurate (w : ℕ) :
    ∃ W, ∀ {n}, 0 < n → ∀ {z : K}, Raw.Accurate W n z → Raw.Accurate w n (ℓ z) := by
  obtain ⟨l, hl⟩ := scaled_projection ℓ
  refine ⟨w+l, fun {n} hn {z} hz => ?_⟩
  obtain ⟨a, ha⟩ := hz
  obtain ⟨k, hk⟩ := hi a
  refine ⟨2 ^ (l*n) * (k : 𝓞 ℚ), fun σ => ?_⟩
  change ‖σ (_ - _ * (algebraMap (𝓞 ℚ) ℚ) _)‖ ≤ _
  rw [map_mul, map_pow, map_ofNat, map_intCast, ← mul_assoc, ← pow_add, ← add_mul,
    ← hk, ← scale_two, ← map_sub]
  refine (hl hn (by positivity) ha σ).trans_eq ?_
  rw [add_mul, pow_add]
  field_simp

omit hi
namespace IntegerCoordinates
variable (I : IntegerCoordinates K)

theorem transfer_accurate (w : ℕ) :
    ∃ W, ∀ {n}, 0 < n → ∀ {z : K}, Raw.Accurate W n z → Raw.Accurate w n (I.split z) :=
  project_accurate I.split I.split_integral w

theorem transfer_dyadic (e : ℕ) (P : Finset (𝓞 K)) :
    ∃ E, ∀ {n}, 0 < n → ∀ {z : K}, Raw.DyadicBound e n z →
      (∀ a ∈ P, Raw.DyadicBound E n (I.split (z * (a : K)))) ∧
        (∀ i, Raw.DyadicBound E n (I.coord i z)) := by
  let f : ↥P ⊕ Fin I.d → K →ₗ[ℚ] ℚ := Sum.elim
    (fun a => I.split.comp (LinearMap.mulRight ℚ (a.val : K))) I.coord
  have hh (i) (x : 𝓞 K) : ∃ z : ℤ, f i (x : K) = z := by
    cases i with
    | inl a => exact I.split_integral (x * a.val)
    | inr j => exact I.coord_integral j x
  choose b hb using fun i => project_dyadic (f i) (hh i) e
  obtain ⟨E, hE⟩ := Finite.exists_le b
  refine ⟨E, fun {n} hn {z} hz => ?_⟩
  have h (i) : Raw.DyadicBound E n (f i z) := (hb i hn hz).weaken (Nat.mul_le_mul_right n (hE i))
  exact ⟨fun a ha => h (.inl ⟨a, ha⟩), fun i => h (.inr i)⟩

end IntegerCoordinates

end
end ZilberPink.Spectrum
