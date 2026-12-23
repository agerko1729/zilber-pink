import ZilberPink.Reciprocal.Precision
import ZilberPink.Reciprocal.Archimedean
import ZilberPink.RationalCurves.Separate

/-!
# A logarithmic denominator bound for ordinary matched invariants
-/

/-!
## Denominators for reciprocal plane equations

Deep poles at an ordinary Hecke match force the multiplier, normalized
by an algebraic constant from a finite list, to approximate the local
discriminant at the fixed shift. Finite-place separation bounds the
precision in terms of the field degree and the Hecke index.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget
open MvPolynomial Pole
noncomputable section

/-- The weighted comparison requires only the first pure term. -/
theorem reciprocal_weights (F : MvPolynomial (Fin 2) Coeff) {d : ℕ} (hd : 0 < d)
    (ht : F.totalDegree ≤ d) (he : F.coeff (Finsupp.single 0 d) ≠ 0) {a : ℂ} (ha : IsAlgebraic ℚ a) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 1 ≤ C ∧ ∀ {x y : ℂ}, y ≠ a → aeval ![x, (y-a)⁻¹] F = 0 →
      Weights D C x y (y-a) := by
  obtain ⟨D, C, hD, hC, h⟩ := extreme_places F 0 1 (by decide) hd ht he
  obtain ⟨m, hm, hi⟩ := denominator ⟨a, mem_algebraicClosure_iff.mpr ha⟩
  obtain ⟨L, hL⟩ := ((finite_conjugates ha).image norm).bddAbove
  have hL' (σ : ℂ ≃+* ℂ) : ‖σ a‖ ≤ L := hL ⟨_, ⟨σ, rfl⟩, rfl⟩
  have hL₀ := (norm_nonneg _).trans (hL' (RingEquiv.refl ℂ))
  refine ⟨m*D, C*(1+L), mul_pos hm hD, one_le_mul_of_one_le_of_one_le hC (by linarith), ?_⟩
  intro x y hya hf
  have hw := sub_ne_zero.mpr hya
  obtain ⟨h₁, h₂⟩ := h _ hf
  change ∀ (S : ValuationSubring ℂ) (u : ℂ), u ∈ S → u*(y-a)⁻¹ ∈ S → u*D*x ∈ S at h₁
  change ∀ σ : ℂ ≃+* ℂ, max ‖σ x‖ 1 ≤ C * max ‖σ ((y-a)⁻¹)‖ 1 at h₂
  constructor
  · intro S v hv hy
    let R := S.toSubring
    have : IsIntegrallyClosedIn R ℂ := inferInstanceAs (IsIntegrallyClosedIn S ℂ)
    have hu : v*m*(y-a) ∈ S := by
      rw [mul_sub, mul_right_comm v (m:ℂ) y, mul_assoc v (m:ℂ) a]
      exact R.sub_mem (R.mul_mem hy (natCast_mem R m)) (R.mul_mem hv (ModularValuation.mem_of_integral R hi))
    rw [show v*((↑(m*D):ℂ)*(y-a)) = v*m*(y-a)*D by push_cast; ring]
    exact ⟨R.mul_mem hu (natCast_mem R D), h₁ S _ hu (by
      rw [mul_assoc, mul_inv_cancel₀ hw, mul_one]
      exact R.mul_mem hv (natCast_mem R m))⟩
  · intro σ
    have hb : ‖σ (y-a)‖ ≤ (1+L)*max ‖σ y‖ 1 := by
      rw [map_sub, add_mul, one_mul]
      exact (norm_sub_le ..).trans (add_le_add (le_max_left ..)
        ((hL' σ).trans (le_mul_of_one_le_right hL₀ (le_max_right ..))))
    calc
      _ ≤ ‖σ (y-a)‖ * (C * max ‖σ ((y-a)⁻¹)‖ 1) :=
        mul_le_mul_of_nonneg_left (h₂ σ) (norm_nonneg _)
      _ = C * max 1 ‖σ (y-a)‖ := by
        rw [mul_left_comm, mul_max_of_nonneg _ _ (norm_nonneg _), mul_one, ← norm_mul,
          ← map_mul, mul_inv_cancel₀ hw, map_one, norm_one]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (max_le (one_le_mul_of_one_le_of_one_le (by linarith)
          (le_max_right ..)) hb) (zero_le_one.trans hC)

open RationalChart
open private div_nat from ZilberPink.RationalCurves.Separate

private theorem finite_multiplier (S : Finset Coeff) :
    ∃ B : ℕ, 0 < B ∧ ∀ {α : ℂ} {m e : ℕ}, RatioLog.Bounded α m m → 0 < e → e ≤ 2^m →
      ∀ c ∈ S, RatioLog.Bounded (α*(c:ℂ)/(e:ℂ)^12) (B*m) (B*m) := by
  choose d h hb using fun c : ↥S => RatioLog.exists_bounded (mem_algebraicClosure_iff.mp c.val.property)
  obtain ⟨L, hL⟩ := Finite.exists_le (fun c => max (d c) (h c))
  refine ⟨13+L, by omega, fun {α m e} hm he he' c hc => ?_⟩
  let i : ↥S := ⟨c, hc⟩
  have h₁ : RatioLog.Bounded (c:ℂ) L L :=
    (hb i).mono ((le_max_left ..).trans (hL i)) ((le_max_right ..).trans (hL i))
  have h₂ : RatioLog.Bounded (α*c) (m+L*m) (m+L*m) :=
    (hm.mul h₁).mono (by rw [mul_comm]; omega) (Nat.add_le_add_left (Nat.le_mul_of_pos_right L hm.pos) m)
  have hu := div_nat h₂ (pow_pos he 12) (show e^12 ≤ 2^(m*12) by
    rw [pow_mul]; exact Nat.pow_le_pow_left he' _)
  rwa [Nat.cast_pow, show m+L*m+m*12 = (13+L)*m by ring] at hu

private theorem log_power {C D n : ℕ} (hD : 0 < D) {B T : ℝ} (hT : 1 ≤ T) (hn : (n:ℝ) ≤ B*T) :
    Real.log ((D:ℝ)^(C*(1+n)^224+1)) ≤ (((C:ℝ)*(1+B)^224+1)*Real.log D)*T^224 := by
  have he : 1+(n:ℝ) ≤ (1+B)*T := by linarith
  have h₁ : (C:ℝ)*(1+(n:ℝ))^224 ≤ (C:ℝ)*(1+B)^224*T^224 := by
    rw [mul_assoc, ← mul_pow]
    gcongr
  have h₂ : (C:ℝ)*(1+(n:ℝ))^224+1 ≤ ((C:ℝ)*(1+B)^224+1)*T^224 := by
    rw [add_mul, one_mul]
    exact add_le_add h₁ (one_le_pow₀ hT)
  rw [Real.log_pow, mul_right_comm _ (Real.log D)]
  push_cast
  exact mul_le_mul_of_nonneg_right h₂ (Real.log_nonneg (Nat.one_le_cast.mpr hD))

/-- No coefficient or shift needs to lie in the field of the two shifted invariants. -/
theorem reciprocal_denominator (F : MvPolynomial (Fin 2) Coeff) {d : ℕ} (hf : PureTerms F d)
    {t : ℂ} (ht : IsAlgebraic ℚ t) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y : K) {N : ℕ},
      0 < N → (y:ℂ) ≠ t → aeval ![(x:ℂ), ((y:ℂ)-t)⁻¹] F = 0 →
      Correspondence N ((x:ℂ)+768) ((y:ℂ)+768) → (x:ℂ)+768 ∉ Andre.singular →
      ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ ((D:ℂ)*(x:ℂ)) ∧ Real.log D ≤ C*(cost K N)^224 := by
  obtain ⟨D, S, hD, hp⟩ := reciprocal_precision F hf ht
  obtain ⟨b, hb, hm⟩ := finite_multiplier S
  obtain ⟨C, hC, hsep⟩ := Schneider.Tate.finite_discriminant_bound ht
  obtain ⟨g, A, hg, _, hw⟩ := reciprocal_weights F hf.positive hf.degree_le hf.first ht
  obtain ⟨L, hL, hl⟩ := weighted_parameter hg A 1
  let T := IntermediateField.adjoin ℚ {t}
  have : FiniteDimensional ℚ T := IntermediateField.adjoin.finiteDimensional ht.isIntegral
  let B := (b:ℝ)*L*Module.finrank ℚ T
  let P := ((C:ℝ)*(1+B)^224+1)*Real.log D
  refine ⟨max P 1, le_max_right .., fun K _ x y {N} hN hy heq hmatch ho => ?_⟩
  let E := T ⊔ K
  have : NumberField E := NumberField.of_module_finite ℚ E
  have hE : K ≤ E := le_sup_right
  have ht' : t ∈ E := (show T ≤ E from le_sup_left) (IntermediateField.mem_adjoin_simple_self ℚ t)
  obtain ⟨z, hz, hx', M, hM, hy'⟩ := hmatch
  have hi : Delta.J z = (x:ℂ) := add_right_cancel hx'
  have hj : Delta.J (frac M z) = (y:ℂ) := add_right_cancel hy'
  obtain ⟨m, hu, hq, hn⟩ := hl E hN hM hz (by rwa [Andre.j, hi])
    (hi ▸ hE x.property) (hj ▸ hE y.property) (E.sub_mem (hE y.property) ht')
    (by rw [hi, hj]; exact hw hy heq)
  let k := C*(1+b*m)^224
  have hk : 0 < k := by unfold k; positivity
  refine ⟨D^(k+1), by positivity, ?_, ?_⟩
  · rw [Nat.cast_pow]
    change _ ∈ (integralClosure ℤ ℂ).toSubring
    by_contra hc
    obtain ⟨V, _, hV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hc
    have hxy : (x:ℂ) ∉ V → (y:ℂ) ∉ V := by
      intro hx hy
      let R := V.toSubring
      have : IsIntegrallyClosedIn R ℂ := inferInstanceAs (IsIntegrallyClosedIn V ℂ)
      have hd : Correspondence N ((x:ℂ)+768) ((y:ℂ)+768) := ⟨z, hz, hx', M, hM, hy'⟩
      have hv := (ModularValuation.correspondence_iff R hN hd).mpr (R.add_mem hy (natCast_mem R 768))
      exact hx (by simpa using R.sub_mem hv (natCast_mem R 768))
    obtain ⟨c, hc, hv, hw, hx, hy, h₁, h₂, h₃, h₄, h₅⟩ := hp V hk hy heq hxy hV
    have h := DiscPart.normalized_close V hN hM hz k hv ht hw
      (hi ▸ hx) (hj ▸ hy) (hi ▸ h₁) (hj ▸ h₂) (hi ▸ h₃) (hj ▸ h₄) h₅
    obtain ⟨e, he, h⟩ := h
    have hd := Nat.dvd_of_mem_divisors he
    have hN' : N ≤ 2^m := by rw [one_mul] at hn; exact_mod_cast hn
    have hβ := hm hq (Nat.pos_of_dvd_of_pos hd hN) ((Nat.le_of_dvd hN hd).trans hN') c hc
    apply hsep hβ (show C*(1+b*m)^224 ≤ k from le_rfl) V hv
    rw [hi, show (c:ℂ)*(x:ℂ)*((y:ℂ)-t)/(x:ℂ) = ((y:ℂ)-t)*c by
      rw [mul_right_comm, mul_div_cancel_right₀ _ (DiscPart.pole_ne V hx), mul_comm], ← mul_assoc] at h
    exact h
  have hm' : (↑(b*m):ℝ) ≤ B * cost K N := by
    rw [Nat.cast_mul]
    apply (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg b)).trans
    have hpos := Real.log_nonneg (Nat.one_le_cast.mpr hN : (1:ℝ) ≤ N)
    unfold B cost
    simp only [mul_assoc]
    rw [← mul_assoc (Module.finrank ℚ T:ℝ), ← Nat.cast_mul]
    gcongr
    exact IntermediateField.finrank_sup_le T K
  rw [Nat.cast_pow]
  exact (log_power hD (cost_one K hN) hm').trans
    (mul_le_mul_of_nonneg_right (le_max_left P 1) (by positivity))

end
end ZilberPink.Legendre.CM.Node.HeckeTarget
