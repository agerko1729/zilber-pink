import ZilberPink.Spectrum.Lifting.Rounding
import ZilberPink.Spectrum.Accuracy
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import ZilberPink.Spectrum.Lifting.FinitePlaces

/-!
# Simultaneous dyadic approximation at infinity

For a totally complex number field one can independently prescribe a
complex scalar at each chosen infinite embedding. Rounding at a common
dyadic scale controls the error in sums of bounded block responses, as
in §A6 of OpenAI's *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Raw
open NumberField
open scoped ComplexConjugate
noncomputable section
variable {K : Type*} [Field K]

private theorem all_embeddings {x : K} {R : ℝ} (h : ∀ v : InfinitePlace K, ‖v.embedding x‖ ≤ R)
    (σ : K →+* ℂ) : ‖σ x‖ ≤ R := by
  simpa only [InfinitePlace.norm_embedding_eq, InfinitePlace.apply] using h (InfinitePlace.mk σ)

/-- The same divisible integral term must work at every chosen place. -/
theorem accurate_of_places {w n : ℕ} {z : K} (a : 𝓞 K)
    (h : ∀ v : InfinitePlace K, ‖v.embedding (z - 2^(w*n) * (a:K))‖ ≤ ((2:ℝ)^(w*n))⁻¹) :
    Accurate w n z := ⟨a, all_embeddings h⟩

variable (K) [NumberField K] [IsTotallyComplex K]

private theorem integral_approx :
    ∃ C : ℝ, ∀ z : InfinitePlace K → ℂ, ∃ y : 𝓞 K, ∀ v, ‖v.embedding (y:K) - z v‖ ≤ C := by
  classical
  obtain ⟨C, _, hC⟩ := LatticeLift.distribution K
  refine ⟨C, fun z => ?_⟩
  let f (σ : K →+* ℂ) :=
    if (InfinitePlace.mk σ).embedding = σ then z (InfinitePlace.mk σ) else conj (z (InfinitePlace.mk σ))
  have hf (σ : K →+* ℂ) : f (ComplexEmbedding.conjugate σ) = conj (f σ) := by
    have h : ComplexEmbedding.conjugate σ ≠ σ := fun h =>
      IsTotallyComplex.complexEmbedding_not_isReal σ (ComplexEmbedding.isReal_iff.mpr h)
    rcases InfinitePlace.embedding_mk_eq σ with he | he <;>
      simp only [f, InfinitePlace.mk_conjugate_eq, he, h, h.symm, ↓reduceIte, Complex.conj_conj]
  obtain ⟨_, y, _, _, _, hy⟩ := hC (fun _ => 0) (by simp) f hf
  exact ⟨y 0, fun v => by simpa [f] using hy 0 v.embedding⟩

theorem arch_round (a b : ℕ) :
    ∃ E : ℕ, ∀ {n : ℕ}, 0 < n → ∀ z : InfinitePlace K → ℂ, (∀ v, ‖z v‖ ≤ 2^(a*n)) →
      ∃ k : K, DyadicBound E n k ∧ ∀ v, ‖v.embedding k - z v‖ ≤ ((2:ℝ)^(b*n))⁻¹ := by
  obtain ⟨C, hc⟩ := integral_approx K
  obtain ⟨c, hc'⟩ := pow_unbounded_of_one_lt C (show (1:ℝ) < 2 by norm_num)
  let E := a + 1 + b + c
  refine ⟨E, fun {n} hn z hz => ?_⟩
  have hc'' : c ≤ c*n := Nat.le_mul_of_pos_right c hn
  have hE : E*n = a*n+n+b*n+c*n := by simp [E, add_mul]
  have hb : C ≤ ((2:ℝ)^(b*n))⁻¹ * 2^(E*n) := by
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right hc'.le (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨y, hy⟩ := hc (fun v => z v * (2:ℂ)^(E*n))
  let k := (y:K) / (2:K)^(E*n)
  have hk : k * (2:K)^(E*n) = (y:K) := div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero)
  have herr (v : InfinitePlace K) : ‖v.embedding k - z v‖ ≤ ((2:ℝ)^(b*n))⁻¹ := by
    have hh := (hy v).trans hb
    rw [← hk, map_mul, map_pow, map_ofNat, ← sub_mul, norm_mul, norm_pow, Complex.norm_ofNat] at hh
    exact le_of_mul_le_mul_right hh (by positivity)
  refine ⟨k, ⟨⟨y, (mul_comm _ _).trans hk⟩, all_embeddings ?_⟩, herr⟩
  intro v
  have hp : ((2:ℝ)^(b*n))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  calc
    ‖v.embedding k‖ ≤ ‖v.embedding k - z v‖ + ‖z v‖ := norm_le_norm_sub_add _ _
    _ ≤ 2^(a*n) + 2^(a*n) := add_le_add ((herr v).trans (hp.trans (one_le_pow₀ (by norm_num)))) (hz v)
    _ = (2:ℝ)^(a*n+1) := by rw [pow_succ, mul_two]
    _ ≤ 2^(E*n) := pow_le_pow_right₀ (by norm_num) (by omega)

variable {K} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The dyadic exponent is uniform in the length, the number of terms
and all block partitions and sizes using the prescribed entry set. -/
theorem arch_round_output (D Y : Raw ι K) (F : Finset (𝓞 K)) (A a h : ℕ) :
    ∃ E : ℕ, ∀ {n t : ℕ}, 0 < n → (t:ℝ) ≤ 2^(A*n) →
      ∀ H : Fin t → Maps D Y n, (∀ j, ∃ s d, Factors s d F (H j)) →
      ∀ z : Fin t → InfinitePlace K → ℂ, (∀ j v, ‖z j v‖ ≤ 2^(a*n)) →
      ∃ k : Fin t → K, (∀ j, DyadicBound E n (k j)) ∧ ∀ (v : InfinitePlace K) x,
        ‖v.embedding (output k H x) - ∑ j, z j v * v.embedding (response (H j) x)‖ ≤
          ((2:ℝ)^(h*n))⁻¹ := by
  obtain ⟨g, hg⟩ := response_bound D Y F
  obtain ⟨E, hE⟩ := arch_round K a (A+g+h)
  refine ⟨E, fun {n t} hn ht H hH z hz => ?_⟩
  choose k hk he using fun j => hE hn (z j) (hz j)
  refine ⟨k, hk, fun v x => ?_⟩
  rw [output, map_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _ : Fin t, ((2:ℝ)^((A+g+h)*n))⁻¹ * 2^(g*n) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [map_mul, ← sub_mul, norm_mul]
      obtain ⟨s, d, hd⟩ := hH j
      exact mul_le_mul (he j v) (hg hd v.embedding x) (norm_nonneg _) (by positivity)
    _ ≤ (2:ℝ)^(A*n) * (((2:ℝ)^((A+g+h)*n))⁻¹ * 2^(g*n)) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by rw [add_mul, add_mul, pow_add, pow_add]; field_simp

end
end ZilberPink.Spectrum.Raw

/-!
## Combining local responses

In §A6 of OpenAI's *Adelic comparison for tensors and Hodge filtrations*,
the finite places supply an integral high error. Dyadic rounding at
infinity keeps that choice of high error and bounds the residual at
every embedding.
-/

namespace ZilberPink.Spectrum.Raw
open NumberField
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*}
  [Field K] [NumberField K] [IsTotallyComplex K]

/-- Local approximations to `U` at the finite places and to `U - P` at
infinity suffice to approximate `P`. The dyadic exponent is uniform in
the local coefficients, the block partitions, and the length. -/
theorem trace_assemble (D Y : Raw ι K) (hY : ∀ x, ∃ y : 𝓞 K, Y.val x = (y:K))
    (F : Finset (𝓞 K)) (S : Finset (FinitePlace K)) (a b h : ℕ) :
    ∃ E : ℕ, ∀ {n t : ℕ}, 0 < n → (t:ℝ) ≤ 2^(b*n) →
      ∀ H : Fin t → Maps D Y n, (∀ j, ∃ s d, Factors s d F (H j)) →
      ∀ (U P : (D.power n).Index → K) (f : S → Fin t → K) (z : InfinitePlace K → Fin t → ℂ),
      (∀ x, (∀ w : S, w.val (U x - output (f w) H x) ≤ w.val (2:K)^((h+1)*n)) ∧
        (∀ w : FinitePlace K, w ∉ S → w (U x) ≤ w (2:K)^((h+1)*n))) →
      (∀ v j, ‖z v j‖ ≤ 2^(a*n)) →
      (∀ (v : InfinitePlace K) x,
        ‖v.embedding (U x - P x) - ∑ j, z v j * v.embedding (response (H j) x)‖ ≤
          ((2:ℝ)^((h+1)*n))⁻¹) →
      ∃ k : Fin t → K, (∀ j, DyadicBound E n (k j)) ∧ ∀ x, Accurate h n (P x - output k H x) := by
  obtain ⟨e, hpatch⟩ := FinitePatch.patch_output (h+1) D Y hY S
  obtain ⟨E, hE⟩ := arch_round_output D Y F b (e+a+1) (h+1)
  refine ⟨E, fun {n t} hn ht H hH U P f z hf hz he => ?_⟩
  obtain ⟨c, hc, hm⟩ := hpatch n hn t H f U hf
  let q j (v : InfinitePlace K) := v.embedding (c j) - z v j
  have hq j v : ‖q j v‖ ≤ 2^((e+a+1)*n) := by
    have hp : (e+a+1)*n = e*n+a*n+n := by simp [add_mul]
    calc
      _ ≤ (2:ℝ)^(e*n) + 2^(a*n) :=
        (norm_sub_le _ _).trans (add_le_add (hc j v.embedding) (hz v j))
      _ ≤ (2:ℝ)^(e*n+a*n) + 2^(e*n+a*n) :=
        add_le_add (pow_le_pow_right₀ (by norm_num) (by omega))
          (pow_le_pow_right₀ (by norm_num) (by omega))
      _ = (2:ℝ)^(e*n+a*n+1) := by rw [pow_succ, mul_two]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨k, hk, hr⟩ := hE hn ht H hH q hq
  refine ⟨k, hk, fun x => ?_⟩
  obtain ⟨m, hm⟩ := hm x
  apply accurate_of_places (2^n * m)
  intro v
  have hm' : (2:K)^(h*n) * (↑((2:𝓞 K)^n * m):K) = U x - output c H x := by
    rw [hm, add_mul, one_mul, pow_add, mul_assoc]
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow, map_ofNat]
  let u := ∑ j, z v j * v.embedding (response (H j) x)
  have hu : (∑ j, q j v * v.embedding (response (H j) x)) = v.embedding (output c H x) - u := by
    simp only [q, sub_mul, Finset.sum_sub_distrib, output, map_sum, map_mul, u]
  have hh := hr v x
  rw [hu] at hh
  rw [hm', show v.embedding (P x - output k H x - (U x - output c H x)) =
    -((v.embedding (U x - P x) - u) + (v.embedding (output k H x) - (v.embedding (output c H x) - u)))
      by simp only [map_sub]; abel, norm_neg]
  refine ((norm_add_le _ _).trans (add_le_add (he v x) hh)).trans ?_
  rw [← two_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity), add_mul, one_mul, pow_add,
    inv_mul_cancel_left₀ (by positivity)]
  exact le_self_pow₀ (by norm_num) hn.ne'

end
end ZilberPink.Spectrum.Raw
