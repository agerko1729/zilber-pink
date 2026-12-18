import ZilberPink.HeightCount
import ZilberPink.LowHeight

/-!
# Finite lists that eventually include every low polynomial (§8.2)

Each test may have its own coefficient field. The coefficients
are in the given affine normalization. The growth exponent for
the length of the list depends only on the number of variables.
-/

namespace ZilberPink.Precision

open Filter MvPolynomial

def tests (I : Type) (k : ℕ) : Set (MvPolynomial I ℂ) :=
  {p | ∃ (K : Type) (_ : Field K) (_ : NumberField K)
    (σ : K →+* ℂ) (q : MvPolynomial I K),
    Module.finrank ℚ K ≤ k ∧ q.totalDegree ≤ k ∧
    (∀ e, Height.logHeight₁ (q.coeff e) ≤ (k : ℝ) * Module.finrank ℚ K * Real.log 2) ∧
    p = map σ q}

variable {I : Type} {l : Filter ℕ} {u : ℕ → ℕ} {g : ℝ}

theorem LowHeight.eventually_tests {f : ℕ → MvPolynomial I ℂ} (hf : LowHeight l u f) :
    ∀ᶠ n in l, f n ∈ tests I (u n) := by
  obtain ⟨D, d, h, hD, hd, hh, hrep⟩ := hf
  filter_upwards [hrep, hD 1, hd 1, hh 1] with n hn h₁ h₂ h₃
  simp only [pow_one] at h₁ h₂ h₃
  obtain ⟨K, hK, hF, σ, q, hdeg, htotal, hheight, he⟩ := hn
  letI := hK
  letI := hF
  refine ⟨K, hK, hF, σ, q, hdeg.trans h₂, htotal.trans h₁, fun e => (hheight e).trans ?_, he⟩
  gcongr

theorem tests_subset (I : Type) (k : ℕ) :
    tests I k ⊆ HeightBox.forms I (k + 2 * k ^ 3) := by
  rintro _ ⟨K, hK, hF, σ, q, hd, hD, hh, rfl⟩
  letI := hK
  letI := hF
  apply HeightBox.forms_mono I _ (HeightBox.forms_of_logHeight_coeffs σ q hd hD hh)
  rw [max_eq_right (Nat.le_add_right ..)]
  ring_nf
  exact le_rfl

theorem degree_le_of_test {p : MvPolynomial I ℂ} {k : ℕ} (hp : p ∈ tests I k) :
    p.totalDegree ≤ k := by
  classical
  obtain ⟨K, hK, hF, σ, q, _, hD, _, rfl⟩ := hp
  letI := hK
  apply le_trans _ hD
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem coeff_le_of_test {p : MvPolynomial I ℂ} {k : ℕ} (hp : p ∈ tests I k) (e : I →₀ ℕ) :
    ‖p.coeff e‖ ≤ (2 : ℝ) ^ (k ^ 2) := by
  obtain ⟨K, hK, hF, σ, q, hd, _, hh, rfl⟩ := hp
  letI := hK
  letI := hF
  rw [coeff_map, pow_two, pow_mul]
  exact norm_le_of_logHeight σ hd (hh e)

theorem tests_finite (I : Type) [Fintype I] (k : ℕ) : (tests I k).Finite :=
  (HeightBox.forms_finite I _).subset (tests_subset I k)

theorem tests_card (I : Type) [Fintype I] {k : ℕ} (hk : 2 ≤ k) :
    (tests I k).ncard ≤ 2 ^ (k ^ (5 * (2 + Fintype.card I))) := by
  let b := k + 2 * k ^ 3
  have h₂ : 4 ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
  have h₃ : k ≤ k ^ 3 := by nlinarith
  have h₅ : b + 2 ≤ k ^ 5 := calc
    b + 2 ≤ 4 * k ^ 3 := by unfold b; omega
    _ ≤ k ^ 2 * k ^ 3 := Nat.mul_le_mul_right _ h₂
    _ = k ^ 5 := by ring
  calc
    _ ≤ (HeightBox.forms I b).ncard :=
      Set.ncard_le_ncard (tests_subset I k) (HeightBox.forms_finite I b)
    _ ≤ 2 ^ ((b + 2) ^ 2 * (b + 1) ^ Fintype.card I) := HeightBox.ncard_forms_le I b
    _ ≤ 2 ^ ((k ^ 5) ^ 2 * (k ^ 5) ^ Fintype.card I) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul
        (Nat.pow_le_pow_left h₅ _) (Nat.pow_le_pow_left (by omega) _))
    _ = _ := by rw [← pow_add, ← pow_mul]

theorem moderate_of_exp {x : ℕ → ℂ} {k : ℕ} (hu : Tendsto u l atTop) (hk : (k : ℝ) ≤ g)
    (hb : ∀ᶠ n in l, ‖x n‖ ≤ Real.exp ((u n : ℝ) ^ k)) : Moderate l u g x := by
  intro a ha
  filter_upwards [hu.eventually (eventually_ge_atTop 1), hb] with n hn hh
  apply hh.trans
  rw [Real.exp_le_exp, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (hk.trans ha.le)

theorem two_pow_le_exp (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp k := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) he k

theorem moderate_tests_card (I : Type) [Fintype I] (hu : Tendsto u l atTop)
    (hg : ((5 * (2 + Fintype.card I) : ℕ) : ℝ) ≤ g) :
    Moderate l u g (fun n => ((tests I (u n)).ncard : ℂ)) := by
  apply moderate_of_exp hu hg
  filter_upwards [hu.eventually (eventually_ge_atTop 2)] with n hn
  rw [Complex.norm_natCast, ← Nat.cast_pow]
  exact le_trans (by exact_mod_cast tests_card I hn)
    (two_pow_le_exp (u n ^ (5 * (2 + Fintype.card I))))

end ZilberPink.Precision
