import ZilberPink.QuadraticSum.Divisors
import Mathlib.Analysis.PSeries

/-!
# Harmonic mass of solutions to a quadratic congruence

Group the pairs by the absolute value $k$ of the middle coefficient.
There are at most two choices of sign and at most
$\tau(k^2+m)$ choices of the first coefficient $a$. Since $a$ is
positive and at least $k$, each pair contributes at most $2/(k+1)$.
The divisor bound and the convergent series of inverse powers give a subpower
bound uniform in the discriminant. Primitivity is not required.
-/

namespace ZilberPink

open Finset
noncomputable section

private theorem inverse_sum_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m : ℕ,
      (∑ k ∈ range (m+1), 1/((k:ℝ)+1)) ≤ D*((m:ℝ)+1)^δ := by
  let f := fun k : ℕ => 1/((k:ℝ)+1)^(1+δ)
  have hf : Summable f := by
    have h := (Real.summable_one_div_nat_rpow (p:=1+δ)).mpr (by linarith)
    simpa only [Nat.cast_add_one] using (summable_nat_add_iff 1).mpr h
  have hn : ∀ k, 0 ≤ f k := by intro k;unfold f;positivity
  refine ⟨∑' k, f k,tsum_nonneg hn,fun m => ?_⟩
  calc
    _ ≤ ∑ k ∈ range (m+1), f k*((m:ℝ)+1)^δ := by
      apply sum_le_sum
      intro k hk
      have he : 1/((k:ℝ)+1) = f k*((k:ℝ)+1)^δ := by
        dsimp only [f]
        rw [Real.rpow_add (by positivity),Real.rpow_one]
        field_simp
      rw [he]
      have hk' : (k:ℝ) ≤ m := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hk))
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (add_le_add_left hk' 1) hδ.le) (hn k)
    _ ≤ _ := by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right (hf.sum_le_tsum _ (fun k _ => hn k)) (by positivity)

private theorem middle_card (m : ℕ) (hm : 0 < m) (T : Finset (ℕ×ℤ)) (k : ℕ)
    (h : ∀ p ∈ T, (p.1:ℤ) ∣ p.2^2+m ∧ p.2.natAbs = k) :
    T.card ≤ (k^2+m).divisors.card * 2 := by
  have he : T ⊆ (k^2+m).divisors ×ˢ {(k:ℤ),-(k:ℤ)} := by
    intro p hp
    obtain ⟨hd,hk⟩ := h p hp
    have hh : |p.2| = (k:ℤ) := by rw [←Int.natCast_natAbs,hk]
    have hv : p.2 = (k:ℤ) ∨ p.2 = -(k:ℤ) := by
      rcases le_total 0 p.2 with ht | ht
      · rw [abs_of_nonneg ht] at hh
        exact Or.inl hh
      rw [abs_of_nonpos ht] at hh
      exact Or.inr (neg_eq_iff_eq_neg.mp hh)
    have ha : p.1 ∣ k^2+m := by
      rw [←sq_abs,hh] at hd
      exact_mod_cast hd
    refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha,by positivity⟩,?_⟩
    simpa only [mem_insert,mem_singleton] using hv
  calc
    _ ≤ _ := card_le_card he
    _ ≤ _ := by rw [card_product];exact Nat.mul_le_mul_left _ (card_insert_le ..)

/-- An upper bound using only divisibility by $a$ and the two size
restrictions on the coefficients. -/
theorem harmonic_bound_dvd (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ), 0 < m → ∀ (T : Finset (ℕ×ℤ)),
      (∀ p ∈ T, 0 < p.1 ∧ p.1 ≤ m ∧ |p.2| ≤ (p.1:ℤ) ∧ (p.1:ℤ) ∣ p.2^2+m) →
      (∑ p ∈ T, 1/(p.1:ℝ)) ≤ C*(m:ℝ)^ε := by
  let δ := ε/3
  have hδ : 0 < δ := by unfold δ;positivity
  obtain ⟨A,hA,ha⟩ := divisor_bound δ hδ
  obtain ⟨D,hD,hd⟩ := inverse_sum_bound δ hδ
  refine ⟨4*A*D*(4:ℝ)^δ,by positivity,fun m hm T hT => ?_⟩
  let R := range (m+1)
  let f := fun p : ℕ×ℤ => p.2.natAbs
  have hp (p) (h : p ∈ T) : f p ≤ p.1 := by
    have hb := (hT p h).2.2.1
    rw [← Int.natCast_natAbs] at hb
    exact_mod_cast hb
  have hmap (p) (h : p ∈ T) : f p ∈ R := mem_range.mpr (Nat.lt_succ_of_le ((hp p h).trans (hT p h).2.1))
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  let B := A*(2*(m:ℝ)^2)^δ
  have hB : 0 ≤ B := by unfold B;positivity
  have hf (k : ℕ) (hk : k ∈ R) :
      (∑ p ∈ T.filter (fun p => f p = k), 1/(p.1:ℝ)) ≤ 4*B*(1/((k:ℝ)+1)) := by
    let U := T.filter (fun p => f p = k)
    have hc := middle_card m hm U k (fun p h =>
      ⟨(hT p (mem_filter.mp h).1).2.2.2,(mem_filter.mp h).2⟩)
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hh : ((k^2+m:ℕ):ℝ) ≤ 2*(m:ℝ)^2 := by
      exact_mod_cast (show k^2+m ≤ 2*m^2 by nlinarith [Nat.pow_le_pow_left hk' 2])
    have hC : ((k^2+m).divisors.card:ℝ) ≤ B := (ha _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hh hδ.le) (by positivity))
    have hu : (U.card:ℝ) ≤ 2*B := by
      have he : (U.card:ℝ) ≤ ((k^2+m).divisors.card:ℝ)*2 := by exact_mod_cast hc
      linarith only [he,hC]
    calc
      _ ≤ ∑ _ ∈ U, 2/((k:ℝ)+1) := by
        apply sum_le_sum
        intro p hh
        obtain ⟨ht,he⟩ := mem_filter.mp hh
        have h₁ := hp p ht
        have h₂ := (hT p ht).1
        rw [he] at h₁
        apply (div_le_div_iff₀ (Nat.cast_pos.mpr h₂) (by positivity)).mpr
        rw [one_mul]
        exact_mod_cast (show k+1 ≤ 2*p.1 by omega)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 2/((k:ℝ)+1))).trans_eq (by ring)
  have hsum := sum_le_sum hf
  rw [sum_fiberwise_of_maps_to hmap,←mul_sum] at hsum
  have hw := Real.rpow_le_rpow (show 0 ≤ (m:ℝ)+1 by positivity) (show (m:ℝ)+1 ≤ 2*m by linarith) hδ.le
  calc
    _ ≤ 4*B*(D*(2*(m:ℝ))^δ) := hsum.trans (mul_le_mul_of_nonneg_left
      ((hd m).trans (mul_le_mul_of_nonneg_left hw hD)) (by positivity))
    _ = 4*A*D*((2*(m:ℝ)^2)*(2*(m:ℝ)))^δ := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 2*(m:ℝ)^2) (by positivity : 0 ≤ 2*(m:ℝ))]
      unfold B
      ring
    _ = _ := by
      rw [show (2*(m:ℝ)^2)*(2*(m:ℝ)) = 4*(m:ℝ)^3 by ring,
        Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul (by positivity)]
      rw [show ((3:ℕ):ℝ)*δ = ε by unfold δ;norm_num;ring]
      ring

/-- Version for binary quadratic forms of discriminant $-m$. -/
theorem harmonic_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ), 0 < m → ∀ (T : Finset (ℕ×ℤ)),
      (∀ p ∈ T, 0 < p.1 ∧ p.1 ≤ m ∧ |p.2| ≤ (p.1:ℤ) ∧ (4*(p.1:ℤ)) ∣ p.2^2+m) →
      (∑ p ∈ T, 1/(p.1:ℝ)) ≤ C*(m:ℝ)^ε := by
  obtain ⟨C,hC,h⟩ := harmonic_bound_dvd ε hε
  refine ⟨C,hC,fun m hm T hT => h m hm T fun p hp => ?_⟩
  obtain ⟨ha,ha',hb,hd⟩ := hT p hp
  exact ⟨ha,ha',hb,(dvd_mul_left _ _).trans hd⟩

end
end ZilberPink
