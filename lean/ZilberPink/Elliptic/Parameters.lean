import ZilberPink.RatioLogUniform

/-!
# Uniform choices of degree and initial vanishing order

After the polynomial is chosen, the first surviving order may be
arbitrarily large. The logarithmic size parameter may then grow,
but the degree must stay fixed.
-/

namespace ZilberPink.Schneider.Parameters

open Filter
noncomputable section

def degree (a b : ℕ) := b^(2*a+6)

def order (a b : ℕ) := b^(3*a+7)

theorem kernel_room (a : ℕ) {b : ℕ} (hb : 2 ≤ b) :
    (degree a b + 1)*b^a ≤ order a b ∧
    6*b*order a b < (degree a b)^2 ∧ 6*b*(order a b)^2 < (degree a b+1)^3 := by
  let L := degree a b
  let h := order a b
  have hr : 1 ≤ L := one_le_pow₀ (by omega : 1 ≤ b)
  have h₁ : 6*b ≤ b^4 := by
    rw [show b^4 = b^3 * b by ring]
    exact Nat.mul_le_mul_right b ((by decide : 6 ≤ 2^3).trans (Nat.pow_le_pow_left hb 3))
  have h₂ : (L+1)*b^a ≤ h := calc
    _ ≤ b*L*b^a := by gcongr; nlinarith only [hr,hb]
    _ = _ := by
      unfold L degree h order
      rw [mul_assoc, ← pow_add, ← pow_succ']
      congr 1
      omega
  refine ⟨h₂, ?_, ?_⟩
  · calc
      _ ≤ b^4 * h := Nat.mul_le_mul_right _ h₁
      _ < L^2 := by
        unfold h order L degree
        rw [← pow_add, ← pow_mul]
        exact Nat.pow_lt_pow_right (by omega) (by omega)
  calc
    _ ≤ b^4 * h^2 := Nat.mul_le_mul_right _ h₁
    _ = L^3 := by
      unfold h order L degree
      rw [← pow_mul,← pow_mul,← pow_add]
      congr 1
      omega
    _ < _ := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)

private theorem eventually_pow (C k : ℕ) : ∀ᶠ b : ℕ in atTop, C*b^k ≤ 2^b := by
  filter_upwards [RatioLog.power_large C k] with b hb
  unfold RatioLog.b at hb
  exact_mod_cast hb.le

theorem initial_room (a : ℕ) : ∀ᶠ b : ℕ in atTop,
    2*degree a b + 2*(degree a b+2)^6 + 6 ≤ 2^b ∧
      degree a b + 2*order a b + 6 ≤ 2^b := by
  filter_upwards [eventually_ge_atTop 2, eventually_pow 2000 ((2*a+6)*6)] with b hb he
  have hp := kernel_room a hb
  let L := degree a b
  have hL : 1 ≤ L := one_le_pow₀ (by omega : 1 ≤ b)
  have h₁ : L ≤ L^6 := Nat.le_self_pow (by decide) L
  have h₂ : (L+2)^6 ≤ 729*L^6 := by
    rw [show (729:ℕ) = 3^6 from rfl,← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have h₃ : order a b ≤ (L+2)^6 := calc
    _ ≤ 6*b*order a b := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ L^2 := hp.2.1.le
    _ ≤ _ := (Nat.pow_le_pow_left (show L ≤ L+2 by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  rw [pow_mul] at he
  change 2000 * L^6 ≤ 2^b at he
  change 2*L + 2*(L+2)^6 + 6 ≤ _ ∧ L + 2*order a b + 6 ≤ _
  omega

/-- Size margins for the analytic interpolation lemma. -/
theorem margins {b H n L : ℕ} {A K : ℝ} (hb : 16 ≤ b) (hA : 1 ≤ A) (ha : A ≤ b)
    (hk : K ≤ (H:ℝ)*(b:ℝ)^2) (hn : b^8 ≤ n) (hh : (L+1)*n^7 ≤ H) :
    A*b ≤ n ∧ K + A*(L+1)*((b:ℝ)*(2*((4*n:ℕ):ℝ)^2))^3 ≤ (H:ℝ)*n/2 ∧
      K + 3*L*(1+A*b) + H*(A*b) + 2 ≤ (H:ℝ)*n/2 := by
  have hb' : (16:ℝ) ≤ b := by exact_mod_cast hb
  have hb1 : (1:ℝ) ≤ b := by linarith
  have hn' : (b:ℝ)^8 ≤ n := by exact_mod_cast hn
  have hn1 := (one_le_pow₀ hb1).trans hn'
  have hh' : ((L:ℝ)+1)*(n:ℝ)^7 ≤ H := by exact_mod_cast hh
  have hL := (le_mul_of_one_le_right (by positivity : 0 ≤ (L:ℝ)+1) (one_le_pow₀ hn1)).trans hh'
  have hH : (1:ℝ) ≤ H := by linarith [Nat.cast_nonneg (α:=ℝ) L]
  have hsq : 1 ≤ (b:ℝ)^2 := one_le_pow₀ hb1
  have h20 : 20 * (b:ℝ)^2 ≤ n := calc
    _ ≤ (b:ℝ)^6 * (b:ℝ)^2 := by
      gcongr
      exact (by norm_num : (20:ℝ) ≤ 16^6).trans (pow_le_pow_left₀ (by positivity) hb' _)
    _ ≤ _ := by rw [← pow_add]; exact hn'
  have hsmall : A*b ≤ (b:ℝ)^2 := by rw [pow_two]; gcongr
  have hg : 10*((H:ℝ)*(b:ℝ)^2) ≤ (H:ℝ)*n/2 := by
    linarith only [mul_le_mul_of_nonneg_left h20 (Nat.cast_nonneg (α:=ℝ) H)]
  have hlarge : (32768:ℝ) ≤ (b:ℝ)^4 :=
    (by norm_num : (32768:ℝ) ≤ 16^4).trans (pow_le_pow_left₀ (by positivity) hb' _)
  have hpoly : A*(L+1)*((b:ℝ)*(2*((4*n:ℕ):ℝ)^2))^3 ≤ (H:ℝ) := calc
    _ = ((L:ℝ)+1) * (32768 * A * (b:ℝ)^3) * (n:ℝ)^6 := by push_cast; ring
    _ ≤ ((L:ℝ)+1) * ((b:ℝ)^4 * (b:ℝ) * (b:ℝ)^3) * (n:ℝ)^6 := by gcongr
    _ = ((L:ℝ)+1) * (b:ℝ)^8 * (n:ℝ)^6 := by ring
    _ ≤ ((L:ℝ)+1) * n * (n:ℝ)^6 := by gcongr
    _ ≤ _ := by rw [mul_assoc, ← pow_succ']; exact hh'
  have hm := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) H) hsq
  refine ⟨by linarith only [hsq,hsmall,h20], by linarith only [hg,hk,hpoly,hm,hH], ?_⟩
  have haux : 3*L*(1+A*b) + H*(A*b) ≤ 3*(H:ℝ)*(1+(b:ℝ)^2) + H*(b:ℝ)^2 := by
    have hLH : (L:ℝ) ≤ H := by linarith only [hL]
    gcongr
  linarith only [haux,hg,hk,hm,hH]

/-- Increase the logarithmic budget only as much as necessary to
cover a later Taylor order. The polynomial degree still uses `b`. -/
theorem later_room (a : ℕ) : ∀ᶠ b : ℕ in atTop, ∀ H ≥ order a b,
    ∃ d : ℕ, b ≤ d ∧ degree a b + 2*H + 6 ≤ 2^d ∧ (degree a b + 1)*d^a ≤ H := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (eventually_pow 40 (3*a+6))
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 2] with b hb hb' H hH
  let L := degree a b
  have h₁ : (L+1)*b^a ≤ H := (kernel_room a hb').1.trans hH
  have hl : L+1 ≤ H := (Nat.le_mul_of_pos_right _ (by positivity : 0 < b^a)).trans h₁
  have hex : ∃ d : ℕ, b ≤ d ∧ L+2*H+6 ≤ 2^d := by
    exact ⟨b+(L+2*H+6), by omega, (by omega : L+2*H+6 ≤ b+(L+2*H+6)).trans Nat.lt_two_pow_self.le⟩
  let d := Nat.find hex
  obtain ⟨hd,hsize⟩ : b ≤ d ∧ L+2*H+6 ≤ 2^d := Nat.find_spec hex
  refine ⟨d, hd, hsize, ?_⟩
  change (L+1)*d^a ≤ H
  rcases hd.eq_or_lt with he|he
  · rwa [← he]
  have hmin := Nat.find_min hex (show d-1 < Nat.find hex by change d-1 < d; omega)
  have ht : 2^d < 20*H := by
    rw [show d = (d-1)+1 by omega, pow_succ]
    omega
  have hm' := hm d (hb.trans he.le)
  have hL : L+1 ≤ 2*d^(2*a+6) := by
    have hh : 1 ≤ L := one_le_pow₀ (show 1 ≤ b by omega)
    have hk : L ≤ d^(2*a+6) := Nat.pow_le_pow_left he.le _
    omega
  have h₂ : 20*((L+1)*d^a) ≤ 40*d^(3*a+6) := calc
    _ ≤ 20*((2*d^(2*a+6))*d^a) := by gcongr
    _ = _ := by rw [mul_assoc 2,← pow_add,show 2*a+6+a = 3*a+6 by omega]; ring
  omega

end
end ZilberPink.Schneider.Parameters
