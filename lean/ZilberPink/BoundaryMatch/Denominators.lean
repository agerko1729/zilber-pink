import ZilberPink.BoundaryMatch.LocalBounds
import ZilberPink.BoundaryMatch.Primes

/-!
# Clearing a pole parameter using a second matched pair
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open Node.HeckeTarget IncidenceCount
noncomputable section

private def Separate (p : ℕ) [Fact p.Prime] (b c : Coeff) (K E : ℕ) : Prop :=
  (c : ℂ) ∉ finitePrime p → ∀ y z : Coeff, relatedJ (y : ℂ) z →
    (∀ n, 0 < n → n ≤ E → ¬Correspondence n (y : ℂ) z) →
    GapBound (finitePrime p) K y b ∨ GapBound (finitePrime p) K z c

private theorem local_separate (p : ℕ) [Fact p.Prime]
    (b c : Coeff) (hb : (b : ℂ) ∉ finitePrime p) :
    ∃ k e, 0 < k ∧ Separate p b c k e := by
  by_cases hc : (c : ℂ) ∈ finitePrime p
  · exact ⟨1, 0, zero_lt_one, fun h => (h hc).elim⟩
  obtain ⟨ε, E, hε, hE, h⟩ := Tate.local_correspondence (padicEmbedding p)
    (lt_of_not_ge (mt (mem_finitePrime p b).mpr hb)) (lt_of_not_ge (mt (mem_finitePrime p c).mpr hc))
  obtain ⟨d, hd, hf⟩ := gap_from_radius p b hε
  obtain ⟨e, he, hg⟩ := gap_from_radius p c hε
  refine ⟨d*e, E, Nat.mul_pos hd he, fun _ y z hm hn => ?_⟩
  by_cases hy : ‖padicEmbedding p (y - b)‖ < ε
  · by_cases hz : ‖padicEmbedding p (z - c)‖ < ε
    · obtain ⟨d, hd', hm⟩ := hm
      exact (hn E hE le_rfl (h y z hy hz d hd' hm)).elim
    exact .inr ((hg z (le_of_not_gt hz)).mono (dvd_mul_left ..))
  exact .inl ((hf y (le_of_not_gt hy)).mono (dvd_mul_right ..))

private theorem pair_separation (F G : Fiber)
    (hF : ∀ i, IsAlgebraic ℚ (F.a i)) (hG : ∀ i, IsAlgebraic ℚ (G.a i)) :
    ∃ K E : ℕ, 0 < K ∧ ∀ (p : ℕ) [Fact p.Prime] (σ : ℂ ≃+* ℂ) {y z : ℂ},
      let V := (finitePrime p).comap σ.toRingHom
      IsAlgebraic ℚ y → IsAlgebraic ℚ z → relatedJ y z →
      (∀ n, 0 < n → n ≤ E → ¬Correspondence n y z) →
      (∀ i j, y ∉ V ∨ F.a i ∉ V ∨ G.a j ∉ V) →
      (∀ i, GapBound V K y (F.a i)) ∨ (∀ j, GapBound V K z (G.a j)) := by
  obtain ⟨K, E, hK, he⟩ := uniform_targets hF hG Separate local_separate
  refine ⟨K, E, hK, ?_⟩
  intro p hp σ y z V hy hz hr hn hsep
  have hh (i j) : GapBound V K y (F.a i) ∨ GapBound V K z (G.a j) := by
    by_cases h₁ : y ∈ V ↔ F.a i ∈ V
    swap; · exact .inl (gap_mixed K h₁)
    by_cases h₂ : z ∈ V ↔ G.a j ∈ V
    swap; · exact .inr (gap_mixed K h₂)
    have h₃ := related_mem (V := V) hr
    have hi := hsep i j
    have hb : F.a i ∉ V := by tauto
    have hc : G.a j ∉ V := by tauto
    obtain ⟨k, e, hk, he', h⟩ := he p (conjA σ (hF i)) (conjA σ (hG j)) ⟨i, σ, rfl⟩ ⟨j, σ, rfl⟩ hb
    rcases h hc (conjA σ hy) (conjA σ hz) (related_conj σ hr) (no_small_conj σ he' hn) with h | h
    · exact .inl (GapBound.comap σ (h.mono hk))
    exact .inr (GapBound.comap σ (h.mono hk))
  by_cases h : ∀ i, GapBound V K y (F.a i)
  · exact .inl h
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact .inr fun j => (hh i j).resolve_left hi

private theorem Fiber.denominator_of_pairs (Z H F G : Fiber)
    (hZ : ∀ i, Z.a i = 0) (hH : ∀ i, IsAlgebraic ℚ (H.a i))
    (hF : ∀ i, IsAlgebraic ℚ (F.a i)) (hG : ∀ i, IsAlgebraic ℚ (G.a i)) :
    ∃ D E : ℕ, 0 < D ∧ ∀ {t x w y z : ℂ}, x ≠ 0 →
      Z.On t x⁻¹ → H.On t w → F.On t y → G.On t z → relatedJ x w → relatedJ y z →
      (∀ d, 0 < d → d ≤ E → ¬Correspondence d y z) →
      (∀ (V : ValuationSubring ℂ) i j k, w ∉ V → H.a i ∉ V → y ∉ V ∨ F.a j ∉ V ∨ G.a k ∉ V) →
      IsIntegral ℤ ((D : ℂ)*t) := by
  obtain ⟨K, E, hK, hs⟩ := pair_separation F G hF hG
  obtain ⟨A, hA, ha⟩ := F.gap_mem hK
  obtain ⟨B, hB, hb⟩ := G.gap_mem hK
  obtain ⟨U, hU, hu⟩ := F.algebraic_off hF
  obtain ⟨W, hW, hw⟩ := G.algebraic_off hG
  obtain ⟨D, hD, hd⟩ := Z.clear_with_extra H hZ hH (Nat.mul_pos hA hB) (hU.union hW)
  refine ⟨D, E, hD, fun {t x w y z} hx hz hh hf hg hr hj hn hv => hd hx hz hh hr ?_⟩
  intro ht he p hp σ i V _ hw' hi
  have hy' := hu (fun h => he (.inl h)) ht hf
  have hz' := hw (fun h => he (.inr h)) ht hg
  rcases hs p σ hy' hz' hj hn (fun j k => hv V i j k hw' hi) with h | h
  · exact mem_denom_mul (ha V hf h) (dvd_mul_right ..)
  exact mem_denom_mul (hb V hg h) (dvd_mul_left ..)

/-- If the target of the first matched pair has a denominator at a place,
the targets of the second pair cannot both be integral there. -/
theorem Fiber.denominator_pairs (Z H F G : Fiber)
    (hZ : ∀ i, Z.a i = 0) (hH : ∀ i, IsAlgebraic ℚ (H.a i))
    (hF : ∀ i, IsAlgebraic ℚ (F.a i)) (hG : ∀ i, IsAlgebraic ℚ (G.a i))
    (hr : ∀ (V : ValuationSubring ℂ) i j k, H.a i ∉ V → F.a j ∉ V ∨ G.a k ∉ V) :
    ∃ D E : ℕ, 0 < D ∧ ∀ {t x w y z : ℂ}, x ≠ 0 →
      Z.On t x⁻¹ → H.On t w → F.On t y → G.On t z → relatedJ x w → relatedJ y z →
      (∀ d, 0 < d → d ≤ E → ¬Correspondence d y z) → IsIntegral ℤ ((D : ℂ)*t) := by
  obtain ⟨D, E, hD, hd⟩ := Fiber.denominator_of_pairs Z H F G hZ hH hF hG
  exact ⟨D, E, hD, fun hx hz hh hf hg ha hb hn =>
    hd hx hz hh hf hg ha hb hn (fun V i j k _ hi => .inr (hr V i j k hi))⟩

/-- For a single isogeny class, no restriction on the finite targets
is needed beyond algebraicity, even for fibers with several targets. -/
theorem Fiber.denominator_triple (Z F G : Fiber)
    (hZ : ∀ i, Z.a i = 0) (hF : ∀ i, IsAlgebraic ℚ (F.a i)) (hG : ∀ i, IsAlgebraic ℚ (G.a i)) :
    ∃ D E : ℕ, 0 < D ∧ ∀ {t x y z : ℂ}, x ≠ 0 →
      Z.On t x⁻¹ → F.On t y → G.On t z → relatedJ x y → relatedJ y z →
      (∀ d, 0 < d → d ≤ E → ¬Correspondence d y z) → IsIntegral ℤ ((D : ℂ)*t) := by
  obtain ⟨D, E, hD, hd⟩ := Fiber.denominator_of_pairs Z F F G hZ hF hF hG
  exact ⟨D, E, hD, fun hx hz hf hg ha hb hn =>
    hd hx hz hf hf hg ha hb hn (fun _ _ _ _ hy _ => .inl hy)⟩

end
end ZilberPink.Legendre.CM.PoleLimits

/-!
## Clearing a pole parameter at two simultaneous poles
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open Node.HeckeTarget IncidenceCount
noncomputable section

private def SeparatePower (m n p : ℕ) [Fact p.Prime] (_b c : Coeff) (K E : ℕ) : Prop :=
  ‖padicEmbedding p c‖ = 1 → ∀ x y : Coeff, x ≠ 0 → y ≠ 0 → relatedJ (x : ℂ) y →
    (∀ d, 0 < d → d ≤ E → ¬Correspondence d (x : ℂ) y) →
    GapBound (finitePrime p) K (x : ℂ)⁻¹ 0 ∨ GapBound (finitePrime p) K (y : ℂ)⁻¹ 0 ∨
      GapBound (finitePrime p) K ((y : ℂ)^n / (x : ℂ)^m) c

private theorem local_power {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (p : ℕ) [Fact p.Prime] (b c : Coeff) (_hb : (b : ℂ) ∉ finitePrime p) :
    ∃ k e, 0 < k ∧ SeparatePower m n p b c k e := by
  by_cases hc : ‖padicEmbedding p c‖ = 1
  swap; · exact ⟨1, 0, zero_lt_one, fun h => (hc h).elim⟩
  obtain ⟨ε, E, hε, hE, h⟩ := Tate.pole_correspondence (padicEmbedding p) c hc m n hm hn
  obtain ⟨d, hd, hf⟩ := gap_from_radius p 0 hε
  obtain ⟨e, he, hg⟩ := gap_from_radius p c hε
  simp only [sub_zero] at hf
  refine ⟨d*e, E, Nat.mul_pos hd he, fun _ x y hx hy hr hi => ?_⟩
  by_cases h₁ : ‖padicEmbedding p x⁻¹‖ < ε
  swap; · exact .inl ((hf _ (le_of_not_gt h₁)).mono (dvd_mul_right ..))
  by_cases h₂ : ‖padicEmbedding p y⁻¹‖ < ε
  swap; · exact .inr (.inl ((hf _ (le_of_not_gt h₂)).mono (dvd_mul_right ..)))
  by_cases h₃ : ‖padicEmbedding p (y^n / x^m - c)‖ < ε
  · obtain ⟨k, hk, hr⟩ := hr
    exact (hi E hE le_rfl (h x y hx hy h₁ h₂ h₃ k hk hr)).elim
  exact .inr (.inr ((hg _ (le_of_not_gt h₃)).mono (dvd_mul_left ..)))

private theorem norm_unit (p : ℕ) [Fact p.Prime] {x : Coeff} (hx : x ≠ 0)
    (h₁ : (x : ℂ) ∈ finitePrime p) (h₂ : (x : ℂ)⁻¹ ∈ finitePrime p) :
    ‖padicEmbedding p x‖ = 1 := by
  refine le_antisymm ((mem_finitePrime p x).mp h₁) ?_
  have h := (mem_finitePrime p x⁻¹).mp h₂
  rw [map_inv₀, norm_inv] at h
  have hp : 0 < ‖padicEmbedding p x‖ := norm_pos_iff.mpr ((map_ne_zero (padicEmbedding p)).mpr hx)
  exact (inv_le_one₀ hp).mp h

private theorem conjA_ne_zero (σ : ℂ ≃+* ℂ) {x : ℂ} (hx : IsAlgebraic ℚ x)
    (h : x ≠ 0) : conjA σ hx ≠ 0 := by
  intro he
  exact h (σ.injective (by simpa [conjA_val] using congrArg Subtype.val he))

private theorem power_separation (Z R : Fiber)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hZ : ∀ i, IsAlgebraic ℚ (Z.a i)) (hR : ∀ i, IsAlgebraic ℚ (R.a i)) :
    ∃ K E : ℕ, 0 < K ∧ ∀ (p : ℕ) [Fact p.Prime] (σ : ℂ ≃+* ℂ) {x y : ℂ} i,
      let V := (finitePrime p).comap σ.toRingHom
      IsAlgebraic ℚ x → IsAlgebraic ℚ y → x ≠ 0 → y ≠ 0 → relatedJ x y →
      (∀ d, 0 < d → d ≤ E → ¬Correspondence d x y) → Z.a i ∉ V →
      (∀ j, R.a j ≠ 0 ∧ R.a j ∈ V ∧ (R.a j)⁻¹ ∈ V) →
      GapBound V K x⁻¹ 0 ∨ GapBound V K y⁻¹ 0 ∨ ∀ j, GapBound V K (y^n / x^m) (R.a j) := by
  obtain ⟨K, E, hK, he⟩ := uniform_targets hZ hR (SeparatePower m n) (local_power hm hn)
  refine ⟨K, E, hK, ?_⟩
  intro p hp σ x y i V hx hy hx0 hy0 hr hi hz hu
  by_cases h₁ : GapBound V K x⁻¹ 0
  · exact .inl h₁
  by_cases h₂ : GapBound V K y⁻¹ 0
  · exact .inr (.inl h₂)
  refine .inr (.inr (fun j => ?_))
  obtain ⟨k, e, hk, he', h⟩ := he p (conjA σ (hZ i)) (conjA σ (hR j)) ⟨i, σ, rfl⟩ ⟨j, σ, rfl⟩ hz
  obtain ⟨hu₀, hu₁, hu₂⟩ := hu j
  change σ (R.a j)⁻¹ ∈ finitePrime p at hu₂
  rw [map_inv₀] at hu₂
  have hc := norm_unit p (conjA_ne_zero σ (hR j) hu₀) hu₁ hu₂
  rcases h hc (conjA σ hx) (conjA σ hy) (conjA_ne_zero σ hx hx0) (conjA_ne_zero σ hy hy0)
    (related_conj σ hr) (no_small_conj σ he' hi) with h | h | h
  · exfalso
    apply h₁
    apply GapBound.comap σ
    simpa only [conjA_val, map_inv₀, map_zero] using h.mono hk
  · exfalso
    apply h₂
    apply GapBound.comap σ
    simpa only [conjA_val, map_inv₀, map_zero] using h.mono hk
  apply GapBound.comap σ
  simpa only [conjA_val, map_div₀, map_pow] using h.mono hk

/-- At a shared pole the finite targets may have denominators. The
ratio of the two powers must have unit targets at those places. -/
theorem Fiber.denominator_shared (X Y Z R : Fiber) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hX : ∀ i, X.a i = 0) (hY : ∀ i, Y.a i = 0)
    (hZ : ∀ i, IsAlgebraic ℚ (Z.a i)) (hR : ∀ i, IsAlgebraic ℚ (R.a i))
    (hu : ∀ (V : ValuationSubring ℂ) j k, Z.a j ∉ V →
      R.a k ≠ 0 ∧ R.a k ∈ V ∧ (R.a k)⁻¹ ∈ V) :
    ∃ D E : ℕ, 0 < D ∧ ∀ {t x y z : ℂ}, x ≠ 0 → y ≠ 0 →
      X.On t x⁻¹ → Y.On t y⁻¹ → Z.On t z → R.On t (y^n / x^m) →
      relatedJ x z → relatedJ x y →
      (∀ d, 0 < d → d ≤ E → ¬Correspondence d x y) → IsIntegral ℤ ((D : ℂ)*t) := by
  obtain ⟨K, E, hK, hs⟩ := power_separation Z R hm hn hZ hR
  obtain ⟨A, hA, ha⟩ := X.gap_mem hK
  obtain ⟨B, hB, hb⟩ := Y.gap_mem hK
  obtain ⟨C, hC, hc⟩ := R.gap_mem hK
  obtain ⟨U, hU, hf⟩ := X.algebraic_off (fun i => by rw [hX i]; exact isAlgebraic_zero)
  obtain ⟨W, hW, hg⟩ := Y.algebraic_off (fun i => by rw [hY i]; exact isAlgebraic_zero)
  obtain ⟨D, hD, hd⟩ := X.clear_with_extra Z hX hZ (Nat.mul_pos hA (Nat.mul_pos hB hC)) (hU.union hW)
  refine ⟨D, E, hD, fun {t x y z} hx hy hX' hY' hZ' hR' hr hj he => hd hx hX' hZ' hr ?_⟩
  intro ht ht' p hp σ i V _ _ hi
  have hx' : IsAlgebraic ℚ x := by
    simpa using (hf (fun h => ht' (.inl h)) ht hX').isIntegral.inv.isAlgebraic
  have hy' : IsAlgebraic ℚ y := by
    simpa using (hg (fun h => ht' (.inr h)) ht hY').isIntegral.inv.isAlgebraic
  rcases hs p σ i hx' hy' hx hy hj he hi (fun j => hu V i j hi) with h | h | h
  · exact mem_denom_mul (ha V hX' (fun j => by rwa [hX j])) (dvd_mul_right ..)
  · exact mem_denom_mul (hb V hY' (fun j => by rwa [hY j]))
      ((dvd_mul_right B C).trans (dvd_mul_left ..))
  exact mem_denom_mul (hc V hR' h) ((dvd_mul_left C B).trans (dvd_mul_left ..))

end
end ZilberPink.Legendre.CM.PoleLimits
