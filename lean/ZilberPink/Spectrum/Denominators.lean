import ZilberPink.Spectrum.IntegralMaps
import ZilberPink.Spectrum.Accuracy

/-!
# Allowing field entries in local matrices

The finite alphabet may contain nonintegral field elements.
The scalar bounds and the error test are unchanged.
-/

namespace ZilberPink.Spectrum.Raw
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

abbrev KMaps (A B : Raw ι K) (n : ℕ) :=
  ∀ i, (A.power n).site i → (B.power n).site i → K

def blockResponse {A B : Raw ι K} {n : ℕ} (P : Blocks n)
    (M : ∀ l, KMaps A B (P.length l)) (x : (A.power n).Index) : K :=
  ∏ l, (B.power (P.length l)).eval (fun i => M l i (fun t => x i (P.pos ⟨l, t⟩)))

def Relaxed (A B : Raw ι K) : Prop :=
  ∀ u : ℝ, 1 < u → ∀ w b : ℕ, ∃ (d e N : ℕ) (F : Finset K),
    ∀ n ≥ N, ∀ s : List (List (Fin n)), Partition s → (∀ t ∈ s, t.length ≤ b) →
      ∃ (r : ℕ) (a : Fin r → K) (P : Fin r → Blocks n) (M : ∀ j l, KMaps A B ((P j).length l)),
        (r : ℝ) ≤ u ^ n ∧ (∀ j, DyadicBound e n (a j)) ∧
        (∀ j, (P j).coarsens s) ∧ (∀ j l, (P j).length l ≤ d) ∧
        (∀ j l i x y, M j l i x y ∈ F) ∧
        ∀ x, Accurate w n ((A.power n).val x - ∑ j, a j * blockResponse (P j) (M j) x)

end
end ZilberPink.Spectrum.Raw

/-!
## Clearing a finite alphabet of field elements

For a block of length k multiply each local matrix by the kth
power of a common denominator. The full response is multiplied
by the same scalar for every partition of a given length.
-/

namespace ZilberPink.Spectrum.Raw
open scoped NumberField
open private clear_table eval_scale from ZilberPink.Spectrum.IntegralMaps
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [NumberField K]

private theorem clear_response (A B : Raw ι K) (F : Finset K) (d : ℕ) :
    ∃ (D : ℕ) (G : Finset (𝓞 K)), 0 < D ∧ ∀ {n s} (P : Blocks n), P.coarsens s →
      (∀ l, P.length l ≤ d) → ∀ M : ∀ l, KMaps A B (P.length l),
      (∀ l i x y, M l i x y ∈ F) → ∃ L : Maps A B n, Factors s d G L ∧
        ∀ x, response L x = (D : K) ^ n * blockResponse P M x := by
  classical
  obtain ⟨D, hd, h⟩ := clear_table (fun z : F => z.val)
  choose v hv using h
  let t (j : Fin (d+1) × ↥F) := (D : 𝓞 K) ^ j.1.val * v j.2
  refine ⟨D ^ Fintype.card ι, Finset.univ.image t, pow_pos hd _, ?_⟩
  intro n s P hP hl M hM
  let N (l : Fin P.q) : Maps A B (P.length l) := fun i x y =>
    t (⟨P.length l - 1, by have := hl l; omega⟩, ⟨M l i x y, hM l i x y⟩)
  refine ⟨assemble P N, ⟨P, hP, hl, N, fun _ _ _ _ => Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, rfl⟩, ?_⟩
  have hc l i x y : (N l i x y : K) = (D : K) ^ P.length l * M l i x y := by
    change (algebraMap (𝓞 K) K) (_ ^ (P.length l - 1) * v _) = _
    have hv' (b : F) : (algebraMap (𝓞 K) K) (v b) = D * b.val := hv b
    rw [map_mul, map_pow, map_natCast, hv', ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (P.nonempty l)]
  have he : ∑ l, P.length l = n := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr P.pos
  intro x
  rw [response_assemble]
  simp only [response, hc, eval_scale, Nat.cast_pow, blockResponse]
  rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow_eq_pow_sum, he, pow_right_comm]

private theorem round_inverse {D : ℕ} (hd : 0 < D) (w : ℕ) :
    ∃ e, ∀ n, ∃ c : K, DyadicBound e n c ∧
      ∀ σ : K →+* ℂ, ‖σ (((D : K) ^ n)⁻¹ - c)‖ ≤ ((2 : ℝ) ^ (w*n))⁻¹ := by
  obtain ⟨e, he⟩ := scalar_round (one : Raw Unit K) hd w
  refine ⟨e, fun n => ?_⟩
  obtain ⟨j, hj, h⟩ := he (Nat.zero_le n) le_rfl
  let c : K := j / 2 ^ (e*n)
  refine ⟨c, dyadic_nat e n j hj, fun σ => ?_⟩
  have hu : ‖σ (1 - c * (D : K) ^ n)‖ ≤ ((2 : ℝ) ^ (w*n))⁻¹ := by
    simpa [one, power, c] using h σ (fun _ _ => ())
  have hn : (D : K) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne')
  have hh : ‖σ (((D : K) ^ n)⁻¹)‖ ≤ 1 := by
    rw [map_inv₀, map_pow, map_natCast, norm_inv, norm_pow, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (Nat.one_le_cast.mpr hd))
  rw [show ((D : K) ^ n)⁻¹ - c = (1 - c * D ^ n) * ((D : K) ^ n)⁻¹ by
    rw [sub_mul, one_mul, mul_assoc, mul_inv_cancel₀ hn, mul_one], map_mul, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hh).trans hu

theorem Blocked.of_relaxed {A B : Raw ι K} (h : Relaxed A B) : Blocked A B := by
  intro u hu w b
  obtain ⟨d, e, N, F, hF⟩ := h u hu (w+1) b
  obtain ⟨D, G, hD, hG⟩ := clear_response A B F d
  obtain ⟨H, hH⟩ := output_bound A B u e G
  obtain ⟨t, ht⟩ := round_inverse (K := K) hD (w+1+H)
  refine ⟨d, t+e, N+1, G, fun n hn s hs hb => ?_⟩
  obtain ⟨r, a, P, M, hr, ha, hP, hd, hM, hx⟩ := hF n (by omega) s hs hb
  choose L hL he using fun j => hG (P j) (hP j) (hd j) (M j) (hM j)
  obtain ⟨c, hc, hround⟩ := ht n
  refine ⟨r, fun j => c * a j, L, hr, fun j => hc.mul (ha j), hL, fun x => ?_⟩
  have hd' : (D : K) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hD.ne')
  have hp : ((D : K) ^ n)⁻¹ * output a L x = ∑ j, a j * blockResponse (P j) (M j) x := by
    rw [output, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [he, mul_left_comm, inv_mul_cancel_left₀ hd']
  have hw : Accurate (w+1) n ((((D : K) ^ n)⁻¹ - c) * output a L x) := by
    refine ⟨0, fun σ => ?_⟩
    rw [show ((0 : 𝓞 K) : K) = 0 from rfl, mul_zero, sub_zero, map_mul, norm_mul]
    refine (mul_le_mul (hround σ) (hH a L hr ha hL σ x) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [add_mul, pow_add]
    field_simp
  have hz := Accurate.add (show 0 < n by omega) (hx x) hw
  rw [← hp, sub_mul, sub_add_sub_cancel] at hz
  simpa only [output, Finset.mul_sum, mul_assoc] using hz

end
end ZilberPink.Spectrum.Raw
