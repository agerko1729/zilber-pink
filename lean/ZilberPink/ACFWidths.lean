import ZilberPink.ACFMarkers

/-!
# Choosing a wide band and a small marking

We use a power of two as the measurement parameter.
Its logarithm is a fixed positive multiple of the
number of extra digits. Both the old scale and the
required width have the prescribed upper bounds.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace SubspaceDetection

open ShortRows

open Filter

variable {I : Ultrafilter ℕ} {u n : ℕ → ℕ}

theorem subpower_of_polynomial {a w : ℕ → ℕ} {N : ℕ} (h : Subpower I a u) (hn : 0 < N)
    (hw : ∀ᶠ i in (I : Filter ℕ), u i ≤ (w i)^N) : Subpower I a w := by
  intro k
  filter_upwards [h (k*N),hw] with i hi hwi
  rw [pow_mul] at hi
  exact le_of_not_gt fun he => (Nat.pow_lt_pow_left he hn.ne').not_ge (hi.trans hwi)

theorem choose_widths (hu : Tendsto u (I : Filter ℕ) atTop) (he : ∀ᶠ i in (I : Filter ℕ), u i ≤ 2^(n i))
    (q t b M : ℕ) : ∃ (s h : ℕ → ℕ) (N : ℕ), 0 < N ∧ Tendsto s (I : Filter ℕ) atTop ∧
      (∀ᶠ i in (I : Filter ℕ), u i ≤ (parameter q (s i))^N ∧ (M+1)*s i ≤ h i ∧ h i ≤ N*s i) ∧
      ∀ i, n i + s i ≤ h i ∧ ((parameter q (s i))^t)^b ≤ 2^(n i) := by
  let L := 2*q^2+1
  let K := L*t*b + 1
  have hK : 0 < K := by unfold K; omega
  let s := fun i => n i / K
  let h := fun i => n i + (M+1)*s i
  let N := 2*K + (M+1)
  have hs : Tendsto s (I : Filter ℕ) atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [hu.eventually (eventually_ge_atTop (2^(k*K))),he] with i hi hei
    exact (Nat.le_div_iff_mul_le hK).mpr ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hi.trans hei))
  refine ⟨s,h,N,by unfold N; omega,hs,?_,?_⟩
  · filter_upwards [he,hs.eventually (eventually_ge_atTop 1)] with i hi hsi
    have hh : n i ≤ (2*K)*s i := by
      have hx := Nat.mod_add_div (n i) K
      change n i % K + K * s i = n i at hx
      have hb := Nat.mod_lt (n i) hK
      have hc := Nat.le_mul_of_pos_right K hsi
      rw [mul_assoc]
      omega
    have hn : h i ≤ N * s i := by
      unfold N h
      rw [add_mul (2*K)]
      exact Nat.add_le_add_right hh _
    refine ⟨hi.trans ?_,Nat.le_add_left _ _,hn⟩
    unfold parameter
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    calc
      n i ≤ N*s i := (Nat.le_add_right _ _).trans hn
      _ ≤ (2*q^2+1)*(N*s i) := Nat.le_mul_of_pos_left _ (by omega)
      _ = _ := by ring
  intro i
  refine ⟨Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _,?_⟩
  unfold parameter
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ = s i * (L*t*b) := by unfold L; ring
    _ ≤ s i * K := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    _ ≤ _ := Nat.div_mul_le_self _ _

end SubspaceDetection

end
end ZilberPink.DyadicOrbit
