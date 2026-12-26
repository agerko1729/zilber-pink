import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.Ideal.Quotient.Operations
import ZilberPink.Spectrum.IntegralMaps
import ZilberPink.Spectrum.Local.Places

/-!
# Finite-place approximation with bounded conjugates

In §A6 of OpenAI's *Adelic comparison for tensors and Hodge filtrations*,
a scalar at one place must be approximated while the new scalar is
close to zero at the other places. We use the Chinese remainder theorem
after clearing a denominator. Reduction in an integral basis bounds
all conjugates. The absolute values are Mathlib's prime-norm values.
-/

namespace ZilberPink.Spectrum.FinitePatch
open NumberField IsDedekindDomain
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem integral_le (v : FinitePlace K) (x : 𝓞 K) : v (x:K) ≤ 1 := by
  rw [← v.norm_embedding_eq]
  exact FinitePlace.norm_le_one K v.maximalIdeal x

theorem integral_of_le (x : K) (hx : ∀ v : FinitePlace K, v x ≤ 1) :
    ∃ y : 𝓞 K, (y:K) = x := by
  apply HeightOneSpectrum.mem_integers_of_valuation_le_one K x
  intro P
  have h := hx (FinitePlace.mk P)
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at h
  exact (WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal P)).mp h

/-- The same integral quotient works at every embedding. -/
theorem dyadic_divisible (m : ℕ) (x : K) (hx : ∀ v : FinitePlace K, v x ≤ v (2:K)^m) :
    ∃ y : 𝓞 K, x = (2:K)^m * (y:K) := by
  have hd : (2:K)^m ≠ 0 := pow_ne_zero _ two_ne_zero
  obtain ⟨y, hy⟩ := integral_of_le (x/(2:K)^m) (by
    intro v
    rw [map_div₀, div_le_one (FinitePlace.pos_iff.mpr hd), map_pow]
    exact hx v)
  exact ⟨y, by rw [hy, mul_div_cancel₀ _ hd]⟩

private def ball (v : FinitePlace K) (N : ℕ) : Ideal (𝓞 K) where
  carrier := {x | v (x:K) ≤ v (N:K)}
  zero_mem' := by
    change v (algebraMap (𝓞 K) K 0) ≤ v (N:K)
    rw [map_zero, map_zero]
    exact v.val.nonneg _
  add_mem' := by
    intro x y hx hy
    change v (algebraMap (𝓞 K) K (x+y)) ≤ v (N:K)
    rw [map_add]
    exact (v.add_le _ _).trans (max_le hx hy)
  smul_mem' := by
    intro x y hy
    change v (algebraMap (𝓞 K) K (x*y)) ≤ v (N:K)
    rw [map_mul, map_mul]
    exact (mul_le_of_le_one_left (v.val.nonneg _) (integral_le v x)).trans hy

private theorem above_ball (v : FinitePlace K) {N : ℕ} (hn : 0 < N)
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hv : ball v N ≤ P) : v.maximalIdeal.asIdeal = P := by
  refine v.maximalIdeal.isMaximal.eq_of_le hP.ne_top ?_
  intro x hx
  have ht : v (x:K) < 1 := by
    rw [← v.norm_embedding_eq]
    exact (FinitePlace.norm_lt_one_iff_mem K _ _).mpr hx
  have hu : 0 < v (N:K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hn.ne')
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one hu ht
  refine hP.mem_of_pow_mem d (hv ?_)
  change v (algebraMap (𝓞 K) K (x^d)) ≤ v (N:K)
  rw [map_pow, map_pow]
  exact hd.le

/-- Simultaneous residue classes at the finite places. Only the
places where the modulus is a nonunit impose a condition. -/
theorem integral_crt (N : ℕ) (hn : 0 < N) (a : FinitePlace K → 𝓞 K) :
    ∃ y : 𝓞 K, ∀ v : FinitePlace K, v ((y:K)-(a v:K)) ≤ v (N:K) := by
  classical
  let B := FinitePlace.hasFiniteMulSupport (Nat.cast_ne_zero.mpr hn.ne' : (N:K) ≠ 0)
  let s := B.toFinset
  have hc : Pairwise (fun v w : s => IsCoprime (ball v.val N) (ball w.val N)) := by
    intro v w hvw
    refine Ideal.coprime_of_no_prime_ge fun P hv hw hp => hvw ?_
    apply Subtype.ext
    apply FinitePlace.maximalIdeal_injective
    exact HeightOneSpectrum.asIdeal_injective ((above_ball _ hn hp hv).trans (above_ball _ hn hp hw).symm)
  obtain ⟨y, hy⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun v : s => ball v.val N) hc (fun v => a v.val)
  refine ⟨y, fun v => ?_⟩
  have he : v ((y-a v : 𝓞 K):K) ≤ v (N:K) := by
    by_cases hv : v ∈ s
    · exact hy ⟨v,hv⟩
    rw [show v (N:K) = 1 from by_contra fun he => hv (B.mem_toFinset.mpr he)]
    exact integral_le v _
  rwa [RingOfIntegers.coe_eq_algebraMap, map_sub] at he

/-- Reduce integral basis coordinates modulo N. The bound on
conjugates is linear in N, uniformly in the given integer. -/
private theorem bounded_rep (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ y : 𝓞 K, ∃ z q : 𝓞 K,
      (y:K) = (z:K) + (N:K)*(q:K) ∧ ∀ σ : K →+* ℂ, ‖σ (z:K)‖ ≤ (N:ℝ)*C := by
  classical
  let b := RingOfIntegers.basis K
  refine ⟨∑ i, house (b i : K), fun N hn y => ?_⟩
  let r i := b.repr y i % (N:ℤ)
  let d i := b.repr y i / (N:ℤ)
  let z := ∑ i, (r i : 𝓞 K)*b i
  let q := ∑ i, (d i : 𝓞 K)*b i
  have he : y = z + (N:𝓞 K)*q := by
    refine (b.sum_repr y).symm.trans ?_
    unfold z q
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : b.repr y i = r i + (N:ℤ)*d i := (Int.emod_add_mul_ediv _ _).symm
    rw [zsmul_eq_mul, hi, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul, mul_assoc]
  refine ⟨z, q, ?_, fun σ => (norm_embedding_le_house (z:K) σ).trans ?_⟩
  · change algebraMap (𝓞 K) K y = _
    rw [he, map_add, map_mul, map_natCast]
  rw [Finset.mul_sum]
  change house (algebraMap (𝓞 K) K (∑ i, (r i : 𝓞 K)*b i)) ≤ _
  rw [map_sum]
  refine (house_sum_le_sum_house _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_mul, map_intCast]
  have hn' : (0:ℤ) < N := Nat.cast_pos.mpr hn
  have hr : |r i| ≤ (N:ℤ) := by
    rw [abs_of_nonneg (Int.emod_nonneg _ hn'.ne')]
    exact (Int.emod_lt_of_pos _ hn').le
  refine (house_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (house_nonneg _))
  rw [house_intCast]
  exact_mod_cast hr

/-- A representative of the simultaneous residue classes with bounded
size at every archimedean place. -/
theorem bounded_crt (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ a : FinitePlace K → 𝓞 K,
      ∃ z : 𝓞 K, (∀ σ : K →+* ℂ, ‖σ (z:K)‖ ≤ (N:ℝ)*C) ∧
        ∀ v : FinitePlace K, v ((z:K)-(a v:K)) ≤ v (N:K) := by
  obtain ⟨C, hb⟩ := bounded_rep K
  refine ⟨C, fun N hn a => ?_⟩
  obtain ⟨y, hy⟩ := integral_crt N hn a
  obtain ⟨z, q, he, hz⟩ := hb N hn y
  refine ⟨z, hz, fun v => ?_⟩
  rw [show (z:K)-(a v:K) = ((y:K)-(a v:K)) + (-((N:K)*(q:K))) by rw [he]; ring]
  refine (v.add_le _ _).trans (max_le (hy v) ?_)
  rw [map_neg_eq_map, map_mul]
  exact mul_le_of_le_one_right (v.val.nonneg _) (integral_le v q)

/-- Approximate any prescribed local targets with a common denominator.
The exponent of the archimedean bound is independent of the denominator
and the chosen targets. -/
theorem patch_all (K : Type*) [Field K] [NumberField K] (h : ℕ) :
    ∃ E : ℕ, ∀ D n : ℕ, 0 < D → 0 < n → ∀ a : FinitePlace K → K,
      (∀ v, ∃ x : 𝓞 K, (x:K) = (D:K)*a v) →
      ∃ b : K, (∀ σ : K →+* ℂ, ‖σ b‖ ≤ (2:ℝ)^(E*n)) ∧
        (∃ x : 𝓞 K, (x:K) = (D:K)*b) ∧ ∀ v : FinitePlace K, v (b-a v) ≤ v (2:K)^(h*n) := by
  classical
  obtain ⟨C, hC⟩ := bounded_crt K
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt C (show (1:ℝ) < 2 by norm_num)
  refine ⟨h+e, fun D n hD hn a ha => ?_⟩
  choose y hy using ha
  have hd : (D:K) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  obtain ⟨z, hz, hs⟩ := hC (D*2^(h*n)) (by positivity) y
  let b := (z:K)/(D:K)
  have hb : (D:K)*b = z := mul_div_cancel₀ _ hd
  refine ⟨b, ?_, ⟨z, hb.symm⟩, fun v => ?_⟩
  · intro σ
    have hr := hz σ
    rw [← hb, map_mul, map_natCast, norm_mul, Complex.norm_natCast, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, mul_assoc] at hr
    refine ((mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hD : (0:ℝ) < D)).mp hr).trans ?_
    rw [add_mul, pow_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact he.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right e hn))
  have hv := hs v
  rw [← hb, hy, ← mul_sub, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, map_mul, map_mul, map_pow] at hv
  exact (mul_le_mul_iff_right₀ (FinitePlace.pos_iff.mpr hd)).mp hv

open scoped Classical in
/-- Patch one scalar and approximate zero at the other places.
The patched scalar is integral outside the specified finite set. -/
theorem patch_one (s : Finset (FinitePlace K)) (D : ℕ) (hD : 0 < D) (h : ℕ) :
    ∃ E : ℕ, ∀ n : ℕ, 0 < n → ∀ v ∈ s, ∀ a : K,
      (∃ x : 𝓞 K, (x:K) = (D:K)^n*a) →
      ∃ b : K, (∀ σ : K →+* ℂ, ‖σ b‖ ≤ (2:ℝ)^(E*n)) ∧
        (∀ w : FinitePlace K, w ∉ s → w b ≤ 1) ∧
        ∀ w ∈ s, w (b - if w = v then a else 0) ≤ w (2:K)^(h*n) := by
  obtain ⟨E, he⟩ := patch_all K h
  refine ⟨E, fun n hn v hv a ha => ?_⟩
  let f := fun w : FinitePlace K => if w = v then a else 0
  have hf (w : FinitePlace K) : ∃ x : 𝓞 K, (x:K) = (D^n:ℕ)*f w := by
    by_cases hw : w = v
    · simpa only [f, if_pos hw, Nat.cast_pow] using ha
    exact ⟨0, by simp [f, hw]⟩
  obtain ⟨b, hb, _, ht⟩ := he (D^n) n (pow_pos hD _) hn f hf
  refine ⟨b, hb, fun w hw => ?_, fun w _ => ht w⟩
  have hj : w ≠ v := fun e => hw (e.symm ▸ hv)
  have ht' := ht w
  rw [show f w = 0 from if_neg hj, sub_zero] at ht'
  have htwo : w (2:K) ≤ 1 := by simpa using integral_le w 2
  exact ht'.trans (pow_le_one₀ (w.val.nonneg _) htwo)

end
end ZilberPink.Spectrum.FinitePatch

/-!
## Patching local simulations over a number field

In §A6 of OpenAI's *Adelic comparison for tensors and Hodge
filtrations*, the finite places may use different simulations.
Index all maps by one list and use zero coefficients for unused
maps. Patching changes only the coefficients. The resulting error
is an integral multiple of the same power of two at every entry.
-/

namespace ZilberPink.Spectrum.FinitePatch
open NumberField
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

open private Raw.clear_table from ZilberPink.Spectrum.IntegralMaps in
/-- Finitely many targets admit a common denominator. Its size does
not enter the conjugate bound, so no denominator bound is required. -/
theorem patch_finite (K : Type*) [Field K] [NumberField K] (h : ℕ) :
    ∃ E : ℕ, ∀ (s : Finset (FinitePlace K)) (n : ℕ), 0 < n → ∀ a : s → K,
      ∃ b : K, (∀ σ : K →+* ℂ, ‖σ b‖ ≤ (2:ℝ)^(E*n)) ∧
        (∀ v : s, v.val (a v - b) ≤ v.val (2:K)^(h*n)) ∧
        (∀ v : FinitePlace K, v ∉ s → v b ≤ v (2:K)^(h*n)) := by
  classical
  obtain ⟨E, he⟩ := patch_all K h
  refine ⟨E, fun s n hn a => ?_⟩
  obtain ⟨D, hD, ha⟩ := Raw.clear_table a
  let f (v : FinitePlace K) := if hv : v ∈ s then a ⟨v,hv⟩ else 0
  have hf (v : FinitePlace K) : ∃ x : 𝓞 K, (x:K) = (D:K)*f v := by
    unfold f
    split
    · exact ha _
    exact ⟨0, by simp⟩
  obtain ⟨b, hb, _, hv⟩ := he D n hD hn f hf
  refine ⟨b, hb, fun v => ?_, fun v h => ?_⟩
  · rw [← neg_sub, map_neg_eq_map]
    simpa only [f, dif_pos v.property] using hv v.val
  simpa only [f, dif_neg h, sub_zero] using hv v

/-- On the rational normalization the required radius at primes
over two is 2 to the power −m. At all other primes it is one. -/
theorem rational_dyadic_iff (v : FinitePlace K) (m : ℕ) (x : K) :
    @Scaled.finiteAbs K _ _ (Scaling.rational K) v x ≤
      (if finitePrime v = 2 then ((2:ℝ)^m)⁻¹ else 1) ↔ v x ≤ v (2:K)^m := by
  letI := Scaling.rational K
  have he : Scaled.finiteAbs v ((2:K)^m) =
      (if finitePrime v = 2 then ((2:ℝ)^m)⁻¹ else 1) := by
    rw [map_pow]
    split
    · rename_i h
      have hh := Scaled.rational_prime_abs v
      rw [h, Nat.cast_ofNat, Nat.cast_ofNat] at hh
      rw [hh, inv_pow]
    · rename_i h
      have hh := Scaled.rational_prime_of_ne v Nat.prime_two h
      rw [Nat.cast_ofNat] at hh
      rw [hh, one_pow]
  rw [← he, ← map_pow]
  exact Real.rpow_le_rpow_iff (v.val.nonneg _) (v.val.nonneg _) (inv_pos.mpr (finiteFactor_pos v))

theorem rational_dyadic (v : FinitePlace K) (m : ℕ) (x : K)
    (h : @Scaled.finiteAbs K _ _ (Scaling.rational K) v x ≤ ((2:ℝ)^m)⁻¹) :
    v x ≤ v (2:K)^m := by
  apply (rational_dyadic_iff v m x).mp
  split
  · exact h
  exact h.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D Y : Raw ι K} {n t : ℕ}

omit [NumberField K] in
theorem response_integral (hY : ∀ x, ∃ y : 𝓞 K, Y.val x = (y:K))
    (L : Raw.Maps D Y n) (x : (D.power n).Index) : ∃ a : 𝓞 K, Raw.response L x = (a:K) := by
  choose z hz using hY
  refine ⟨∑ y : (Y.power n).Index, (∏ i, L i (x i) (y i)) * ∏ j : Fin n, z (fun i => y i j), ?_⟩
  change (∑ y : (Y.power n).Index, (∏ i, (L i (x i) (y i):K)) * ∏ j : Fin n, Y.val (fun i => y i j)) =
    algebraMap (𝓞 K) K _
  simp only [map_sum, map_mul, map_prod, hz, RingOfIntegers.coe_eq_algebraMap]

theorem response_le_one (hY : ∀ x, ∃ y : 𝓞 K, Y.val x = (y:K)) (v : FinitePlace K)
    (L : Raw.Maps D Y n) (x : (D.power n).Index) : v (Raw.response L x) ≤ 1 := by
  obtain ⟨a, ha⟩ := response_integral hY L x
  rw [ha]
  exact integral_le v a

/-- An entrywise finite-place error in the coefficients propagates
without a factor from the number of terms. -/
theorem output_near (hY : ∀ x, ∃ y : 𝓞 K, Y.val x = (y:K)) (v : FinitePlace K)
    (H : Fin t → Raw.Maps D Y n) (a b : Fin t → K) {δ : ℝ} (hδ : 0 ≤ δ)
    (hab : ∀ j, v (a j-b j) ≤ δ) (x : (D.power n).Index) :
    v (Raw.output a H x - Raw.output b H x) ≤ δ := by
  simp only [Raw.output, ← Finset.sum_sub_distrib, ← sub_mul]
  by_cases hs : (Finset.univ : Finset (Fin t)).Nonempty
  · refine (IsNonarchimedean.apply_sum_le_sup v.add_le hs).trans (Finset.sup'_le _ _ fun j _ => ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_right (v.val.nonneg _) (response_le_one hY v (H j) x)).trans (hab j)
  rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty, map_zero]
  exact hδ

/-- Uniform finite-place patching of integral tensor responses.
All maps remain unchanged. No bound on the local coefficients or
their denominators is assumed. -/
theorem patch_output (h : ℕ) (D Y : Raw ι K) (hY : ∀ x, ∃ y : 𝓞 K, Y.val x = (y:K))
    (s : Finset (FinitePlace K)) :
    ∃ E : ℕ, ∀ n : ℕ, 0 < n → ∀ (t : ℕ) (H : Fin t → Raw.Maps D Y n)
      (a : s → Fin t → K) (U : (D.power n).Index → K),
      (∀ x, (∀ v : s, v.val (U x - Raw.output (a v) H x) ≤ v.val (2:K)^(h*n)) ∧
        (∀ v : FinitePlace K, v ∉ s → v (U x) ≤ v (2:K)^(h*n))) →
      ∃ b : Fin t → K, (∀ j (σ : K →+* ℂ), ‖σ (b j)‖ ≤ (2:ℝ)^(E*n)) ∧
        ∀ x, ∃ y : 𝓞 K, U x - Raw.output b H x = (2:K)^(h*n)*(y:K) := by
  classical
  obtain ⟨E, hE⟩ := patch_finite K h
  refine ⟨E, fun n hn t H a U hU => ?_⟩
  choose b hb hnear hfar using fun j : Fin t => hE s n hn (fun v => a v j)
  refine ⟨b, hb, fun x => dyadic_divisible _ _ fun v => ?_⟩
  have step (c : Fin t → K) (hx : v (U x - Raw.output c H x) ≤ v (2:K)^(h*n))
      (hc : ∀ j, v (c j - b j) ≤ v (2:K)^(h*n)) :
      v (U x - Raw.output b H x) ≤ v (2:K)^(h*n) := by
    rw [← sub_add_sub_cancel (U x) (Raw.output c H x) (Raw.output b H x)]
    exact (v.add_le _ _).trans (max_le hx (output_near hY v H c b (pow_nonneg (v.val.nonneg _) _) hc x))
  by_cases hv : v ∈ s
  · exact step (a ⟨v,hv⟩) ((hU x).1 ⟨v,hv⟩) (fun j => hnear j ⟨v,hv⟩)
  refine step (fun _ => 0) ?_ (fun j => ?_)
  · simpa only [Raw.output, zero_mul, Finset.sum_const_zero, sub_zero] using (hU x).2 v hv
  simpa only [zero_sub, map_neg_eq_map] using hfar j v hv

end
end ZilberPink.Spectrum.FinitePatch
