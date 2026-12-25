import Mathlib.NumberTheory.Padics.Complex
import ZilberPink.BoundaryMatch.Matches

/-!
# Detecting integrality by conjugates at every finite prime
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open Set Polynomial Node.HeckeTarget
noncomputable section

private theorem extend_ring (R : ValuationSubring Coeff) :
    ∃ V : ValuationSubring ℂ, ∀ x : Coeff, (x : ℂ) ∈ V ↔ x ∈ R := by
  let f := algebraMap Coeff ℂ
  let S := LocalSubring.map f R.toLocalSubring
  obtain ⟨V, hV⟩ := S.exists_le_valuationSubring
  refine ⟨V, fun x => ⟨fun hx => ?_, fun h => hV.1 ⟨x, h, rfl⟩⟩⟩
  by_contra hn
  have hx0 : (x : ℂ) ≠ 0 := fun e => hn ((Subtype.ext e : x = 0).symm ▸ R.zero_mem)
  have hi : (x : ℂ)⁻¹ ∈ S.toSubring := ⟨x⁻¹, (R.mem_or_inv_mem x).resolve_left hn, rfl⟩
  have hu : IsUnit (Subring.inclusion hV.1 ⟨(x : ℂ)⁻¹, hi⟩) :=
    isUnit_iff_exists_inv.mpr ⟨⟨x, hx⟩, Subtype.ext (inv_mul_cancel₀ hx0)⟩
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp (hV.2.1 _ hu)
  have he : (y : ℂ) = x := by simpa [Subtype.ext_iff, inv_mul_eq_iff_eq_mul₀ hx0] using hy
  obtain ⟨z, hz, he'⟩ := y.property
  exact hn ((f.injective (he'.trans he)) ▸ hz)

variable (p : ℕ) [Fact p.Prime]

def padicEmbedding : Coeff →+* ℂ_[p] :=
  letI : IsAlgClosure ℚ Coeff := algebraicClosure.isAlgClosure ℚ ℂ
  (IsAlgClosed.lift (R := ℚ) (S := Coeff) (M := ℂ_[p])).toRingHom

private def disk : ValuationSubring Coeff where
  carrier := {x | ‖padicEmbedding p x‖ ≤ 1}
  one_mem' := by simp
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [mem_setOf_eq, map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
  neg_mem' := by simp
  mul_mem' {x y} hx hy := by
    simp only [mem_setOf_eq, map_mul, norm_mul]
    exact mul_le_one₀ hx (norm_nonneg _) hy
  mem_or_inv_mem' x := by
    change ‖padicEmbedding p x‖ ≤ 1 ∨ ‖padicEmbedding p x⁻¹‖ ≤ 1
    rw [map_inv₀, norm_inv]
    exact (le_total _ 1).imp_right inv_le_one_of_one_le₀

def finitePrime : ValuationSubring ℂ := (extend_ring (disk p)).choose

theorem mem_finitePrime (x : Coeff) : (x : ℂ) ∈ finitePrime p ↔ ‖padicEmbedding p x‖ ≤ 1 :=
  (extend_ring (disk p)).choose_spec x

theorem norm_padic_nat (n : ℕ) : ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by
  simpa [PadicComplex.coe_eq] using PadicComplex.norm_extends' p (n : ℚ_[p])

private theorem integer_of_mem {q : ℚ} (h : ∀ (p : ℕ) [Fact p.Prime], (q : ℂ) ∈ finitePrime p) :
    ∃ n : ℤ, (n : ℂ) = (q : ℂ) := by
  have hd : q.den = 1 := by
    by_contra hn
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn
    letI := Fact.mk hp
    have hq : ‖(q : ℂ_[p])‖ ≤ 1 := by
      rw [←map_ratCast (padicEmbedding p)]
      exact (mem_finitePrime p q).mp (h p)
    have he : ‖(q : ℂ_[p])‖ = ‖(q : ℚ_[p])‖ := by
      simpa [PadicComplex.coe_eq] using PadicComplex.norm_extends' p (q : ℚ_[p])
    have hu := PadicInt.isUnit_iff.mp (PadicInt.isUnit_den q (he ▸ hq))
    exact (PadicInt.norm_natCast_lt_one_iff.mpr hpd).ne hu
  exact ⟨q.num, by simp [Rat.cast_def, hd]⟩

/-- It suffices to choose one place over each rational prime,
provided the estimate holds at all complex conjugates. -/
theorem integral_of_conjugates {x : ℂ} (ha : IsAlgebraic ℚ x)
    (h : ∀ (p : ℕ) [Fact p.Prime] (σ : ℂ ≃+* ℂ), σ x ∈ finitePrime p) :
    IsIntegral ℤ x := by
  classical
  let T := range fun σ : ℂ ≃+* ℂ => σ x
  letI : Fintype T := (finite_conjugates ha).fintype
  let P := ∏ y : T, (X - C (y : ℂ))
  have hm : P.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hx : P.eval x = 0 := by
    have hT : x ∈ T := ⟨RingEquiv.refl ℂ, rfl⟩
    rw [show P = ∏ y : T, (X - C (y : ℂ)) from rfl, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨x, hT⟩) (by simp)
  have hT (σ : ℂ ≃+* ℂ) (y : T) : σ (y : ℂ) ∈ T := by
    obtain ⟨τ, hτ⟩ := y.property
    exact ⟨τ.trans σ, congrArg σ hτ⟩
  have he (σ : ℂ ≃+* ℂ) : P.map σ.toRingHom = P := by
    let π : Equiv.Perm T := {
      toFun := fun y => ⟨σ y, hT σ y⟩
      invFun := fun y => ⟨σ.symm y, hT σ.symm y⟩
      left_inv := fun _ => Subtype.ext (σ.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (σ.apply_symm_apply _) }
    simp only [P, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    exact Equiv.prod_comp π (fun y => X - C (y : ℂ))
  have hc : P ∈ lifts (Int.castRingHom ℂ) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    obtain ⟨q, hq⟩ := rational_of_fixed fun σ => (coeff_map σ.toRingHom i).symm.trans
      (congrArg (fun Q : Polynomial ℂ => Q.coeff i) (he σ))
    rw [←hq]
    apply integer_of_mem
    intro p hp
    let R := (finitePrime p).toSubring
    have hP : P ∈ lifts R.subtype := by
      apply Subsemiring.prod_mem
      intro y _
      obtain ⟨σ, hσ⟩ := y.property
      have hy : (y : ℂ) ∈ R := hσ ▸ h p σ
      exact (mem_lifts _).mpr ⟨X - C ⟨_, hy⟩, by simp⟩
    obtain ⟨v, hv⟩ := (lifts_iff_coeff_lifts P).mp hP i
    rw [hq, ←hv]
    exact v.property
  obtain ⟨q, hq⟩ := (mem_lifts P).mp hc
  rw [←hq] at hm hx
  exact ⟨q, monic_of_injective Int.cast_injective hm, by simpa [aeval_def, eval_map] using hx⟩
end
end ZilberPink.Legendre.CM.PoleLimits

/-!
## Denominators on an individual valuation ring
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open IncidenceCount
open private bounded from ZilberPink.PlaneCurves.Fibers
noncomputable section

theorem mem_denom_mul {V : ValuationSubring ℂ} {x : ℂ} {M N : ℕ}
    (h : (M : ℂ) * x ∈ V) (hd : M ∣ N) : (N : ℂ) * x ∈ V := by
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.cast_mul, mul_comm (M : ℂ), mul_assoc]
  exact V.toSubring.mul_mem (natCast_mem _ _) h

/-- The ratio which cancels a factor of the equation at a finite limit. -/
def RatioBound (V : ValuationSubring ℂ) (K : ℕ) (y b : ℂ) : Prop :=
  y - b ≠ 0 ∧ (K : ℂ) * (y / (y - b)) ∈ V

theorem RatioBound.mono {V : ValuationSubring ℂ} {K L : ℕ} {y b : ℂ}
    (h : RatioBound V K y b) (hd : K ∣ L) : RatioBound V L y b :=
  ⟨h.1, mem_denom_mul h.2 hd⟩

theorem ratioBound_of_mem {V : ValuationSubring ℂ} {y b : ℂ}
    (hy : y ∉ V) (hb : b ∈ V) (K : ℕ) : RatioBound V K y b := by
  have he : y - b ∉ V := fun h => hy (by simpa using V.toSubring.add_mem h hb)
  have he' : y - b ≠ 0 := fun e => he (e.symm ▸ V.zero_mem)
  refine ⟨he', V.toSubring.mul_mem (natCast_mem _ _) ?_⟩
  rw [show y / (y - b) = 1 + b * (y - b)⁻¹ by field_simp; ring]
  exact V.toSubring.add_mem V.one_mem
    (V.toSubring.mul_mem hb ((V.mem_or_inv_mem _).resolve_left he))

theorem Fiber.pole_mem (F : Fiber) (hz : ∀ i, F.a i = 0) :
    ∃ D : ℕ, 0 < D ∧ ∀ (V : ValuationSubring ℂ) {t x : ℂ},
      x ≠ 0 → F.On t x⁻¹ → x ∈ V → (D : ℂ) * t ∈ V := by
  obtain ⟨D, _, hD, _, hd, _⟩ := bounded F.Q
  refine ⟨D, hD, fun V {t x} hx hf hv => ?_⟩
  by_cases ht : t ∈ V
  · exact V.toSubring.mul_mem (natCast_mem _ _) ht
  have h := hd V ![t⁻¹, x*x⁻¹, x] (by
    intro i
    fin_cases i
    · exact (V.mem_or_inv_mem t).resolve_left ht
    · change x*x⁻¹ ∈ V
      rw [mul_inv_cancel₀ hx]; exact V.one_mem
    exact hv)
  rw [←hf (fun e => ht (e.symm ▸ V.zero_mem)) x] at h
  simpa only [hz, sub_zero, mul_inv_cancel₀ hx, Finset.prod_const_one, mul_one] using h

private theorem Fiber.factor_mem (F : Fiber) {K : ℕ} (hK : 0 < K) :
    ∃ D : ℕ, 0 < D ∧ ∀ (V : ValuationSubring ℂ) {t y s : ℂ} (u : Fin F.m → ℂ),
      F.On t y → s ∈ V → s * y ∈ V → (∀ i, u i ∈ V) →
      (∀ i, s * (y - F.a i) * u i = (K : ℂ)) → (D : ℂ) * t ∈ V := by
  obtain ⟨D, _, hD, _, hd, _⟩ := bounded F.Q
  refine ⟨D * K^F.m, Nat.mul_pos hD (pow_pos hK _), fun V {t y s} u hf hs hsy hu he => ?_⟩
  by_cases ht : t ∈ V
  · exact V.toSubring.mul_mem (natCast_mem _ _) ht
  have h := hd V ![t⁻¹, s*y, s] (by
    intro i
    fin_cases i
    · exact (V.mem_or_inv_mem t).resolve_left ht
    · exact hsy
    exact hs)
  rw [←hf (fun e => ht (e.symm ▸ V.zero_mem)), ←mul_assoc] at h
  have he' : (∏ i, s * (y - F.a i)) * (∏ i, u i) = (K : ℂ)^F.m := by
    rw [←Finset.prod_mul_distrib]
    simp [he]
  rw [Nat.cast_mul, Nat.cast_pow, mul_right_comm, ←he', ←mul_assoc]
  exact V.toSubring.mul_mem h (V.toSubring.prod_mem (fun i _ => hu i))

theorem Fiber.finite_mem (F : Fiber) {K : ℕ} (hK : 0 < K) :
    ∃ D : ℕ, 0 < D ∧ ∀ (V : ValuationSubring ℂ) {t y : ℂ},
      F.On t y → y ∉ V → (∀ i, RatioBound V K y (F.a i)) → (D : ℂ) * t ∈ V := by
  obtain ⟨D, hD, hd⟩ := F.factor_mem hK
  refine ⟨D, hD, fun V {t y} hf hy hu => ?_⟩
  have hy' : y ≠ 0 := fun e => hy (e.symm ▸ V.zero_mem)
  exact hd V (s := y⁻¹) _ hf ((V.mem_or_inv_mem y).resolve_left hy)
    (by rw [inv_mul_cancel₀ hy']; exact V.one_mem) (fun i => (hu i).2)
    (fun i => by field_simp [(hu i).1])

/-- Uniform separation in the affine coordinate and in its normalization
by the invariant. -/
def GapBound (V : ValuationSubring ℂ) (K : ℕ) (y b : ℂ) : Prop :=
  RatioBound V K y b ∧ (K : ℂ) * (y - b)⁻¹ ∈ V

theorem GapBound.mono {V : ValuationSubring ℂ} {K L : ℕ} {y b : ℂ}
    (h : GapBound V K y b) (hd : K ∣ L) : GapBound V L y b :=
  ⟨h.1.mono hd, mem_denom_mul h.2 hd⟩

theorem GapBound.comap {V : ValuationSubring ℂ} {K : ℕ} (σ : ℂ ≃+* ℂ) {y b : ℂ}
    (h : GapBound V K (σ y) (σ b)) : GapBound (V.comap σ.toRingHom) K y b := by
  refine ⟨⟨sub_ne_zero.mpr (fun e => h.1.1 (by rw [e, sub_self])), ?_⟩, ?_⟩
  · change σ ((K : ℂ) * (y / (y - b))) ∈ V
    simpa using h.1.2
  change σ ((K : ℂ) * (y - b)⁻¹) ∈ V
  simpa using h.2

theorem Fiber.gap_mem (F : Fiber) {K : ℕ} (hK : 0 < K) :
    ∃ D : ℕ, 0 < D ∧ ∀ (V : ValuationSubring ℂ) {t y : ℂ},
      F.On t y → (∀ i, GapBound V K y (F.a i)) → (D : ℂ) * t ∈ V := by
  obtain ⟨D, hD, hd⟩ := F.factor_mem hK
  obtain ⟨E, hE, he⟩ := F.finite_mem hK
  refine ⟨D*E, Nat.mul_pos hD hE, fun V {t y} hf hu => ?_⟩
  by_cases hy : y ∈ V
  · refine mem_denom_mul (hd V (s := 1) _ hf V.one_mem (by rwa [one_mul])
      (fun i => (hu i).2) ?_) (dvd_mul_right ..)
    intro i
    field_simp [(hu i).1.1]
  exact mem_denom_mul (he V hf hy (fun i => (hu i).1)) (dvd_mul_left ..)

theorem related_mem {V : ValuationSubring ℂ} {x y : ℂ} (h : relatedJ x y) :
    x ∈ V ↔ y ∈ V := by
  have : IsIntegrallyClosedIn V.toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn V ℂ)
  obtain ⟨n, hn, hc⟩ := h
  exact ModularValuation.correspondence_iff V.toSubring hn hc

/-- Algebraicity alone follows using valuation rings which contain every algebraic number. -/
theorem Fiber.algebraic_aux (Z F : Fiber) (hz : ∀ i, Z.a i = 0)
    (ha : ∀ i, IsAlgebraic ℚ (F.a i)) {t x y : ℂ} (hx : x ≠ 0)
    (hZ : Z.On t x⁻¹) (hF : F.On t y) (hr : relatedJ x y) : IsAlgebraic ℚ t := by
  obtain ⟨A, hA, h₁⟩ := Z.pole_mem hz
  obtain ⟨B, hB, h₂⟩ := F.finite_mem (K := 1) zero_lt_one
  have ht : IsIntegral ℚ ((↑(A*B) : ℂ) * t) := by
    change _ ∈ (integralClosure ℚ ℂ).toSubring
    by_contra h
    obtain ⟨V, hV, hv⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn h
    apply hv
    by_cases hc : x ∈ V
    · exact mem_denom_mul (h₁ V hx hZ hc) (dvd_mul_right ..)
    have hy := mt (related_mem (V := V) hr).mpr hc
    exact mem_denom_mul (h₂ V hF hy fun i => ratioBound_of_mem hy (hV (ha i).isIntegral) 1)
      (dvd_mul_left ..)
  have h : IsIntegral ℚ (↑(A*B) : ℂ) := by
    simpa using isIntegral_algebraMap (A := ℂ) (x := (↑(A*B) : ℚ))
  have h' := h.inv.mul ht
  rw [←mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.mul_pos hA hB).ne'), one_mul] at h'
  exact h'.isAlgebraic

end
end ZilberPink.Legendre.CM.PoleLimits

/-!
## Uniform constants over exceptional primes and conjugate targets
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open Set Node.HeckeTarget IncidenceCount
noncomputable section

private theorem choose_bounds {ι : Type} [Finite ι] {P : ι → ℕ → ℕ → Prop}
    (h : ∀ i, ∃ k e, 0 < k ∧ P i k e) :
    ∃ K E : ℕ, 0 < K ∧ ∀ i, ∃ k e, k ∣ K ∧ e ≤ E ∧ P i k e := by
  classical
  letI := Fintype.ofFinite ι
  choose k e hk he using h
  exact ⟨∏ i, k i, Finset.univ.sup e, Finset.prod_pos (fun i _ => hk i),
    fun i => ⟨k i, e i, Finset.dvd_prod_of_mem _ (Finset.mem_univ i),
      Finset.le_sup (Finset.mem_univ i), he i⟩⟩

def targets (F : Fiber) : Set Coeff :=
  {b | ∃ i, ∃ σ : ℂ ≃+* ℂ, σ (F.a i) = (b : ℂ)}

private theorem finite_targets {F : Fiber} (ha : ∀ i, IsAlgebraic ℚ (F.a i)) :
    (targets F).Finite := by
  have h := Set.finite_iUnion (fun i => finite_conjugates (ha i))
  apply (h.preimage (f := fun x : Coeff => (x : ℂ)) Subtype.val_injective.injOn).subset
  rintro _ ⟨i, σ, he⟩
  exact mem_iUnion.mpr ⟨i, σ, he⟩

private abbrev Pr := {p : ℕ // p.Prime}
private local instance (p : Pr) : Fact p.val.Prime := ⟨p.2⟩

private def outside (b : Coeff) : Set Pr :=
  {p | (b : ℂ) ∉ finitePrime p.1}

private theorem finite_outside (b : Coeff) : (outside b).Finite := by
  obtain ⟨D, hD, hi⟩ := denominator b
  apply ((finite_Iic D).preimage (f := fun p : Pr => p.1) Subtype.val_injective.injOn).subset
  intro p hp
  change p.1 ≤ D
  apply Nat.le_of_dvd hD
  let V := finitePrime p.1
  have : IsIntegrallyClosedIn V.toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn V ℂ)
  have hb := lt_of_not_ge (mt (mem_finitePrime p.1 b).mpr hp)
  have hd := (mem_finitePrime p.1 ((D : Coeff) * b)).mp (ModularValuation.mem_of_integral V.toSubring hi)
  rw [map_mul, map_natCast, norm_mul, norm_padic_nat] at hd
  apply Padic.norm_natCast_lt_one_iff.mp
  exact lt_of_not_ge fun hn => (not_lt_of_ge hd) (hb.trans_le (le_mul_of_one_le_left (norm_nonneg _) hn))

/-- Combine the estimates using only primes at which the first target has a denominator. -/
theorem uniform_targets {F G : Fiber} (hF : ∀ i, IsAlgebraic ℚ (F.a i))
    (hG : ∀ i, IsAlgebraic ℚ (G.a i))
    (P : (p : ℕ) → [Fact p.Prime] → Coeff → Coeff → ℕ → ℕ → Prop)
    (h : ∀ (p : ℕ) [Fact p.Prime] (b c : Coeff), (b : ℂ) ∉ finitePrime p →
      ∃ k e, 0 < k ∧ P p b c k e) :
    ∃ K E : ℕ, 0 < K ∧ ∀ (p : ℕ) [Fact p.Prime] (b c : Coeff),
      b ∈ targets F → c ∈ targets G → (b : ℂ) ∉ finitePrime p →
      ∃ k e, k ∣ K ∧ e ≤ E ∧ P p b c k e := by
  letI := (finite_targets hF).to_subtype
  letI := (finite_targets hG).to_subtype
  letI (b : Coeff) := (finite_outside b).to_subtype
  let I := Σ b : targets F, outside b.1 × targets G
  obtain ⟨K, E, hK, he⟩ := choose_bounds (fun i : I => h i.2.1.1.1 i.1.1 i.2.2.1 i.2.1.2)
  exact ⟨K, E, hK, fun p hp b c hb hc hbp =>
    he ⟨⟨b, hb⟩, ⟨⟨p, hp.out⟩, hbp⟩, ⟨c, hc⟩⟩⟩

theorem cleared_dvd {k K : ℕ} {t : ℂ} (h : IsIntegral ℤ ((k : ℂ) * t)) (hd : k ∣ K) :
    IsIntegral ℤ ((K : ℂ) * t) := by
  obtain ⟨a, rfl⟩ := hd
  rw [Nat.cast_mul, mul_comm (k : ℂ), mul_assoc]
  exact ((integralClosure ℤ ℂ).toSubring).mul_mem (natCast_mem _ a) h

/-- The finitely many exceptional pole parameters require one more
constant, since each occurring value is already algebraic. -/
theorem clear_finite {S : Set ℂ} (h : S.Finite) :
    ∃ D : ℕ, 0 < D ∧ ∀ x ∈ S, IsAlgebraic ℚ x → IsIntegral ℤ ((D : ℂ) * x) := by
  let T := (fun x : Coeff => (x : ℂ)) ⁻¹' S
  letI : Finite T := (h.preimage Subtype.val_injective.injOn).to_subtype
  have hs (x : T) : ∃ d _e : ℕ, 0 < d ∧ IsIntegral ℤ ((d : ℂ) * x.1) := by
    obtain ⟨d, hd, hi⟩ := denominator x.1
    exact ⟨d, 0, hd, hi⟩
  obtain ⟨D, _, hD, hd⟩ := choose_bounds hs
  refine ⟨D, hD, fun x hx ha => ?_⟩
  obtain ⟨_, _, he, _, hi⟩ := hd ⟨⟨x, mem_algebraicClosure_iff.mpr ha⟩, hx⟩
  exact cleared_dvd hi he

/-- A radius at a single prime gives a denominator for both ratios. -/
theorem gap_from_radius (p : ℕ) [hp : Fact p.Prime] (b : Coeff) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∀ y : Coeff, ε ≤ ‖padicEmbedding p (y - b)‖ →
      GapBound (finitePrime p) k y b := by
  let τ := padicEmbedding p
  have h₁ : ‖(p : ℂ_[p])‖ < 1 := by
    rw [norm_padic_nat]
    exact Padic.norm_natCast_lt_one_iff.mpr dvd_rfl
  obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one (div_pos hε (show 0 < 1 + ‖τ b‖ by positivity)) h₁
  let k := p^s
  have hk : ‖(k : ℂ_[p])‖ * (1 + ‖τ b‖) ≤ ε := by
    rw [show (k : ℂ_[p]) = (p : ℂ_[p])^s by simp [k], norm_pow]
    exact (le_div_iff₀ (by positivity)).mp hs.le
  refine ⟨k, pow_pos hp.out.pos _, fun y hy => ?_⟩
  have hy' : (y : ℂ) - b ≠ 0 := by
    intro he
    have : y = b := Subtype.ext (sub_eq_zero.mp he)
    simpa [this] using hε.trans_le hy
  have hmem (a : Coeff) (ha : ‖τ a‖ ≤ 1 + ‖τ b‖) :
      (k : ℂ) * (a : ℂ) / (y - b) ∈ finitePrime p := by
    apply (mem_finitePrime p ((k : Coeff) * a / (y - b))).mpr
    rw [map_div₀, map_mul, map_natCast, norm_div, norm_mul, div_le_one (hε.trans_le hy)]
    exact (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans (hk.trans hy)
  refine ⟨⟨hy', ?_⟩, ?_⟩
  · rw [show (k : ℂ) * (y / (y - b)) = k + k * (b : ℂ) / (y - b) by field_simp; ring]
    exact (finitePrime p).toSubring.add_mem (natCast_mem _ _) (hmem b (by linarith))
  simpa [div_eq_mul_inv] using hmem 1 (by simp)

theorem gap_mixed {V : ValuationSubring ℂ} {y b : ℂ} (K : ℕ)
    (h : ¬ (y ∈ V ↔ b ∈ V)) : GapBound V K y b := by
  let R := V.toSubring
  have he : y - b ∉ V := by
    intro hv
    apply h
    exact ⟨fun hy => by simpa using R.sub_mem hy hv, fun hb => by simpa using R.add_mem hv hb⟩
  have hd := (V.mem_or_inv_mem _).resolve_left he
  refine ⟨?_, R.mul_mem (natCast_mem _ _) hd⟩
  by_cases hy : y ∈ V
  · exact ⟨fun e => he (e.symm ▸ V.zero_mem), R.mul_mem (natCast_mem _ _)
      (by rw [div_eq_mul_inv]; exact R.mul_mem hy hd)⟩
  exact ratioBound_of_mem hy (by tauto) K

def conjA (σ : ℂ ≃+* ℂ) {x : ℂ} (hx : IsAlgebraic ℚ x) : Coeff :=
  restrictAut σ ⟨x, mem_algebraicClosure_iff.mpr hx⟩

theorem conjA_val (σ : ℂ ≃+* ℂ) {x : ℂ} (hx : IsAlgebraic ℚ x) :
    (conjA σ hx : ℂ) = σ x := rfl

theorem related_conj (σ : ℂ ≃+* ℂ) {x y : ℂ} (h : relatedJ x y) : relatedJ (σ x) (σ y) := by
  obtain ⟨n, hn, he⟩ := h
  exact ⟨n, hn, he.map hn σ⟩

theorem no_small_conj (σ : ℂ ≃+* ℂ) {x y : ℂ} {e E : ℕ} (he : e ≤ E)
    (h : ∀ n, 0 < n → n ≤ E → ¬Correspondence n x y) :
    ∀ n, 0 < n → n ≤ e → ¬Correspondence n (σ x) (σ y) := by
  intro n hn hle hc
  exact h n hn (hle.trans he) (by simpa using hc.map hn σ.symm)

theorem integral_denominator {D : ℕ} {t : ℂ} (ht : IsAlgebraic ℚ t)
    (h : ∀ (p : ℕ) [Fact p.Prime] (σ : ℂ ≃+* ℂ),
      (D : ℂ) * t ∈ (finitePrime p).comap σ.toRingHom) :
    IsIntegral ℤ ((D : ℂ) * t) := by
  have hD : IsIntegral ℚ (D : ℂ) := by simpa using isIntegral_algebraMap (A := ℂ) (x := (D : ℚ))
  exact integral_of_conjugates (hD.mul ht.isIntegral).isAlgebraic h
/-- It remains to test only primes where a finite target of the
first matched pair has a denominator and the two matched values
are outside the valuation ring. -/
theorem Fiber.clear_with_extra (Z H : Fiber) (hZ : ∀ i, Z.a i = 0)
    (hH : ∀ i, IsAlgebraic ℚ (H.a i)) {A : ℕ} (hA : 0 < A) {S : Set ℂ} (hS : S.Finite) :
    ∃ D : ℕ, 0 < D ∧ ∀ {t x w : ℂ}, x ≠ 0 → Z.On t x⁻¹ → H.On t w → relatedJ x w →
      (IsAlgebraic ℚ t → t ∉ S → ∀ (p : ℕ) [Fact p.Prime] (σ : ℂ ≃+* ℂ) i,
        let V := (finitePrime p).comap σ.toRingHom
        x ∉ V → w ∉ V → H.a i ∉ V → (A : ℂ) * t ∈ V) →
      IsIntegral ℤ ((D : ℂ) * t) := by
  obtain ⟨B, hB, hb⟩ := Z.pole_mem hZ
  obtain ⟨C, hC, hc⟩ := H.finite_mem (K := 1) zero_lt_one
  obtain ⟨D, hD, hd⟩ := clear_finite hS
  refine ⟨D * (A * (B*C)), by positivity, fun {t x w} hx hz hh hr h => ?_⟩
  have ha := Z.algebraic_aux H hZ hH hx hz hh hr
  by_cases hs : t ∈ S
  · exact cleared_dvd (hd t hs ha) (dvd_mul_right ..)
  apply cleared_dvd (K := D * (A * (B*C))) (k := A * (B*C)) _ (dvd_mul_left ..)
  apply integral_denominator ha
  intro p hp σ
  let V := (finitePrime p).comap σ.toRingHom
  by_cases he : x ∈ V
  · exact mem_denom_mul (hb V hx hz he) ((dvd_mul_right B C).trans (dvd_mul_left ..))
  have hw := mt (related_mem (V := V) hr).mpr he
  by_cases hi : ∀ i, H.a i ∈ V
  · exact mem_denom_mul (hc V hh hw fun i => ratioBound_of_mem hw (hi i) 1)
      ((dvd_mul_left C B).trans (dvd_mul_left ..))
  obtain ⟨i, hi⟩ := not_forall.mp hi
  exact mem_denom_mul (h ha hs p σ i he hw hi) (dvd_mul_right ..)
end
end ZilberPink.Legendre.CM.PoleLimits
