import ZilberPink.LowFlagSystems

/-!
# Low flag equations with subpower bit lengths

It suffices to control the logarithms of the entry
bounds, even when the entries themselves exceed every
fixed power of the precision scale.
-/

namespace ZilberPink.Precision

open Filter MvPolynomial
variable {l : Filter ℕ} {u v : ℕ → ℕ}

private theorem exp_estimate (C : ℝ) (N : ℕ) :
    ∃ k : ℕ, ∀ t : ℕ, C * (1 + (2:ℝ)^t)^N ≤ 2^(k+(t+1)*N) := by
  obtain ⟨k,hk⟩ := exists_nat_ge C
  have hk' : C ≤ (2:ℝ)^k := hk.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le)
  refine ⟨k,fun t => ?_⟩
  have ht : 1 + (2:ℝ)^t ≤ 2^(t+1) := by
    rw [pow_succ]
    linarith only [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := t)]
  rw [pow_add,pow_mul]
  exact mul_le_mul hk' (pow_le_pow_left₀ (by positivity) ht _) (by positivity) (by positivity)

open scoped Classical in
theorem lowHeightList_of_bits {I J : Type} [Finite I] (S : I → MvPolynomial J ℤ)
    {E : ℕ → Finset (MvPolynomial I ℤ)} {D N : ℕ} {C : ℝ}
    (hu : Tendsto u l atTop) (hv : Subpower l v u)
    (hd : ∀ᶠ a in l, ∀ p ∈ E a, p.totalDegree ≤ D)
    (hh : ∀ᶠ a in l, ∀ p ∈ E a, ∀ e, ‖((p.coeff e : ℤ) : ℂ)‖ ≤ C * (1 + (2:ℝ)^(v a))^N) :
    LowHeightList l u (fun a => (E a).image (fun p => map (Int.castRingHom ℂ) (bind₁ S p))) := by
  obtain ⟨d,B,_,h⟩ := integral_substitution_bound S D
  obtain ⟨K,hK⟩ := exp_estimate (B*C) N
  let k := fun a => max (max 1 d) (K + (v a+1)*N)
  have hk : Subpower l k u := (subpower_const hu _).max
    ((subpower_const hu K).add hu ((hv.add hu (subpower_const hu 1)).mul (subpower_const hu N)))
  apply lowHeightList_of_tests hu hk
  filter_upwards [hd,hh] with a hda hha p hp
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
  let f := bind₁ S q
  obtain ⟨hdeg,he⟩ := h q (hda q hq)
  have hb (e) : ‖((f.coeff e : ℤ) : ℂ)‖ ≤ (2:ℝ)^(k a) := calc
    _ ≤ B * (C * (1+2^(v a))^N) := he _ (hha q hq) e
    _ ≤ 2^(K + (v a+1)*N) := by rw [← mul_assoc]; exact hK (v a)
    _ ≤ _ := pow_le_pow_right₀ one_le_two (le_max_right _ _)
  refine ⟨ℚ,inferInstance,inferInstance,algebraMap ℚ ℂ,map (Int.castRingHom ℚ) f,?_,?_,?_,?_⟩
  · rw [Module.finrank_self]
    exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (Finset.sup_mono (support_map_subset _ f)).trans
      (hdeg.trans ((le_max_right _ _).trans (le_max_left _ _)))
  · intro e
    rw [coeff_map,Module.finrank_self,Nat.cast_one,mul_one]
    change Height.logHeight₁ ((f.coeff e : ℤ) : ℚ) ≤ _
    rw [logHeight_intCast,← Real.log_pow]
    exact Real.log_le_log (zero_lt_one.trans_le (le_max_right _ _)) (max_le (hb e) (one_le_pow₀ one_le_two))
  · rw [MvPolynomial.map_map]
    exact congrArg (fun g : ℤ →+* ℂ => map g f) (Subsingleton.elim _ _)

end ZilberPink.Precision

namespace ZilberPink.Coordinates.Tensor

open Filter MvPolynomial

theorem low_flagSystems_of_bits {r : ℕ} (w : ℤ) (a : Fin r → ℤ)
    {Q : ℕ → Matrix (Fin r) (Fin r) ℚ} {B : ℕ → Mat r}
    (hB : ∀ i, Polarized w a (Q i) (B i)) (n : ℕ → ℤ) {l : Filter ℕ} {u v : ℕ → ℕ}
    (hu : Tendsto u l atTop) (hv : Subpower l v u) (hb : ∀ᶠ i in l, pointBasisHeight w a (B i) ≤ 2^(v i)) :
    ∃ F : ∀ i, FlagSystem (hB i) (n i), ∀ (I : Type) (S : Fin r × Fin r → MvPolynomial I ℤ),
      Precision.LowHeightList l u (fun i => (F i).pullback S) := by
  obtain ⟨C,N,hc,h⟩ := uniform_flagSystem_of_basisHeight r (MatrixWords.characterDegree w a)
  choose F hm hk hV hcard hd he using fun i => h w a le_rfl (hB i) (n i)
  refine ⟨F,fun I S => Precision.lowHeightList_of_bits S hu hv (.of_forall hd) (C := C) (N := N) ?_⟩
  filter_upwards [hb] with i hi p hp e
  refine (he i p hp e).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
  exact pow_le_pow_left₀ (by positivity) (add_le_add_right (by exact_mod_cast hi) 1) _

end ZilberPink.Coordinates.Tensor
