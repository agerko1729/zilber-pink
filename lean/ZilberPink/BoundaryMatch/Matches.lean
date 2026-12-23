import ZilberPink.BoundaryMatch.Height
import ZilberPink.ModularCurves.ComplexHeight

/-!
# Finiteness of simultaneous matches from equations at infinity
-/

/-!
## Clearing the denominator of an auxiliary pole coordinate

At every pole of t the first invariant tends to infinity, the
second to an algebraic integer. Other poles of the first
invariant are unrestricted. Use the equations of these fibers
to control all finite places of t on the Hecke locus.
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open MvPolynomial IncidenceCount
open private bounded from ZilberPink.PlaneCurves.Fibers
noncomputable section

theorem Fiber.denominator_aux (F H : Fiber)
    (hz : ∀ i, F.a i = 0) (hi : ∀ i, IsIntegral ℤ (H.a i)) :
    ∃ D : ℕ, 0 < D ∧ ∀ {t x y : ℂ}, x ≠ 0 → F.On t x⁻¹ → H.On t y → relatedJ x y →
      IsIntegral ℤ ((D:ℂ)*t) := by
  obtain ⟨C, _, hC, _, hc, _⟩ := bounded F.Q
  obtain ⟨D, _, hD, _, hd, _⟩ := bounded H.Q
  refine ⟨C*D, Nat.mul_pos hC hD, fun {t x y} hx hf hh ⟨n, hn, he⟩ => ?_⟩
  change _ ∈ (integralClosure ℤ ℂ).toSubring
  by_contra ht
  obtain ⟨V, _, ht⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn ht
  let R := V.toSubring
  have : IsIntegrallyClosedIn R ℂ := inferInstanceAs (IsIntegrallyClosedIn V ℂ)
  have ht' : t ∉ R := fun h => ht (R.mul_mem (natCast_mem R _) h)
  have ht₀ : t ≠ 0 := fun e => ht' (e.symm ▸ R.zero_mem)
  have inv (z : ℂ) (h : z ∉ R) : z⁻¹ ∈ R := (V.mem_or_inv_mem z).resolve_left h
  by_cases hv : x ∈ R
  · have hz' := hc V ![t⁻¹, x*x⁻¹, x] (by
      intro i
      fin_cases i
      · exact inv _ ht'
      · change x*x⁻¹ ∈ V
        rw [mul_inv_cancel₀ hx]; exact V.one_mem
      exact hv)
    rw [←hf ht₀ x] at hz'
    simp only [hz, sub_zero, mul_inv_cancel₀ hx, Finset.prod_const_one, mul_one] at hz'
    apply ht
    rw [Nat.cast_mul, mul_comm (C:ℂ), mul_assoc]
    exact R.mul_mem (natCast_mem R _) hz'
  have hy : y ∉ R := mt (ModularValuation.correspondence_iff R hn he).mpr hv
  have hy' : y ≠ 0 := fun e => hy (e.symm ▸ R.zero_mem)
  have hu (i) : y-H.a i ≠ 0 ∧ y/(y-H.a i) ∈ R := by
    have hi := ModularValuation.mem_of_integral R (hi i)
    have he : y-H.a i ∉ R := fun h => hy (by simpa using R.add_mem h hi)
    have he' : y-H.a i ≠ 0 := fun e => he (e.symm ▸ R.zero_mem)
    refine ⟨he', ?_⟩
    rw [show y/(y-H.a i) = 1+H.a i*(y-H.a i)⁻¹ by field_simp; ring]
    exact R.add_mem R.one_mem (R.mul_mem hi (inv _ he))
  have hh' := hd V ![t⁻¹, y⁻¹*y, y⁻¹] (by
    intro i
    fin_cases i
    · exact inv _ ht'
    · change y⁻¹*y ∈ V
      rw [inv_mul_cancel₀ hy']; exact V.one_mem
    exact inv _ hy)
  rw [←hh ht₀, ←mul_assoc] at hh'
  have he' : (∏ i, y⁻¹*(y-H.a i))*(∏ i, y/(y-H.a i)) = 1 := by
    rw [←Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun i _ => by field_simp [(hu i).1])
  apply ht
  rw [Nat.cast_mul, mul_assoc, ←mul_one ((D:ℂ)*t), ←he', ←mul_assoc ((D:ℂ)*t)]
  exact R.mul_mem (natCast_mem R C) (R.mul_mem hh' (R.prod_mem (fun i _ => (hu i).2)))

private theorem cleared (G : MvPolynomial (Fin 3) Node.HeckeTarget.Coeff) :
    ∃ (n : ℕ) (P : PrimeChart.Pol 2), ∀ x t : ℂ, t ≠ 0 →
      t^n * aeval ![t⁻¹, 1, x] G = eval ![x, t] P := by
  induction G using MvPolynomial.induction_on with
  | C c => exact ⟨0, C (c:ℂ), fun _ _ _ => by simp⟩
  | add G H ih ih' =>
    obtain ⟨n, P, h⟩ := ih
    obtain ⟨m, Q, h'⟩ := ih'
    refine ⟨n+m, X 1^m * P + X 1^n * Q, fun x t ht => ?_⟩
    simp only [map_add, map_mul, map_pow, eval_X, Matrix.cons_val_one, Matrix.cons_val_zero, ←h x t ht, ←h' x t ht]
    rw [pow_add]
    ring
  | mul_X G i ih =>
    obtain ⟨n, P, h⟩ := ih
    fin_cases i
    · refine ⟨n+1, P, fun x t ht => ?_⟩
      rw [map_mul, aeval_X, pow_succ, ←h x t ht]
      change t^n*t*(_*t⁻¹) = _
      field_simp
    · refine ⟨n, P, fun x t ht => ?_⟩
      rw [map_mul, aeval_X, ←h x t ht]
      change t^n*(_*1) = _
      rw [mul_one]
    refine ⟨n, P * X 0, fun x t ht => ?_⟩
    rw [map_mul, aeval_X, map_mul, eval_X, ←h x t ht, ←mul_assoc]
    rfl

/-- The zero fiber condition on the inverse invariant provides
a plane equation for comparison of heights in either direction. -/
theorem Fiber.auxiliary_relation (F : Fiber) (hz : ∀ i, F.a i = 0) :
    ∃ P : PrimeChart.Pol 2, P ≠ 0 ∧
      ∀ {x t : ℂ}, x ≠ 0 → t ≠ 0 → F.On t x⁻¹ → eval ![x, t] P = 0 := by
  obtain ⟨n, P, h⟩ := cleared F.Q
  let S : PrimeChart.Pol 2 := X 1 ^ (n+1) - P
  have he (x t : ℂ) (ht : t ≠ 0) :
      eval ![x, t] S = t^n * (t - aeval ![t⁻¹, 1, x] F.Q) := by
    simp only [S, map_sub, map_pow, eval_X, Matrix.cons_val_one, Matrix.cons_val_zero, ←h x t ht]
    rw [pow_succ, mul_sub]
  have hn : S ≠ 0 := by
    obtain ⟨_, B, _, hB, _, hb⟩ := bounded F.Q
    let t : ℂ := (B+1:ℝ)
    have hnorm : ‖t‖ = B+1 := by rw [show t = (B+1:ℝ) from rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have ht : t ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; linarith)
    have hg := hb (RingEquiv.refl ℂ) ![t⁻¹, 1, 1] (by
      intro i
      fin_cases i
      · change ‖t⁻¹‖ ≤ 1
        rw [norm_inv, hnorm]
        exact inv_le_one_of_one_le₀ (by linarith)
      · exact (norm_one : ‖(1:ℂ)‖ = 1).le
      exact (norm_one : ‖(1:ℂ)‖ = 1).le)
    intro e
    have hh := he 1 t ht
    rw [e, map_zero] at hh
    have hh' := sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ ht))
    change ‖aeval ![t⁻¹, 1, 1] F.Q‖ ≤ B at hg
    rw [←hh', hnorm] at hg
    linarith
  refine ⟨S, hn, fun {x t} hx ht hf => ?_⟩
  have hh := hf ht x
  simp only [hz, sub_zero, mul_inv_cancel₀ hx, Finset.prod_const_one, mul_one] at hh
  rw [he x t ht, ←hh, sub_self, mul_zero]

end
end ZilberPink.Legendre.CM.PoleLimits

/-!
## Algebraicity along a fiber equation

At inverse pole coordinate zero, the equation in the other coordinate
specializes to a product of monic linear factors. Testing at an algebraic
value outside their roots excludes only finitely many pole coordinates.
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open Node.HeckeTarget Set Polynomial
noncomputable section

private def chart (F : Fiber) (a : Fin F.m → Coeff) (u v : Polynomial Coeff) :
    Polynomial Coeff :=
  (∏ i, (v - C (a i))) - u * MvPolynomial.aeval ![u, v, 1] F.Q

private theorem chart_eval (F : Fiber) (a : Fin F.m → Coeff) (u v : Polynomial Coeff) (x : ℂ) :
    aeval x (chart F a u v) = (∏ i, (aeval x v - (a i : ℂ))) -
      aeval x u * MvPolynomial.aeval ![aeval x u, aeval x v, 1] F.Q := by
  have h : (aeval x).comp (MvPolynomial.aeval ![u, v, 1]) =
      MvPolynomial.aeval ![aeval x u, aeval x v, 1] := by
    ext i
    fin_cases i <;> simp
  simp only [chart, map_sub, map_prod, map_mul, aeval_C]
  rw [← h]
  rfl

/-- Outside finitely many pole coordinates, an algebraic value forces every
partner in the fiber to be algebraic when the limits are algebraic. -/
theorem Fiber.algebraic_off (F : Fiber) (ha : ∀ i, IsAlgebraic ℚ (F.a i)) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ {t x : ℂ}, t ∉ E → IsAlgebraic ℚ t → F.On t x →
      IsAlgebraic ℚ x := by
  let a : Fin F.m → Coeff := fun i => ⟨F.a i, mem_algebraicClosure_iff.mpr (ha i)⟩
  obtain ⟨b, hb⟩ := (finite_range a).exists_notMem
  let P := chart F a X (C b)
  have hP : P ≠ 0 := by
    intro he
    have h := chart_eval F a X (C b) 0
    rw [show chart F a X (C b) = 0 from he, map_zero, aeval_X, zero_mul, sub_zero, aeval_C] at h
    apply (Finset.prod_ne_zero_iff.mpr ?_) h.symm
    intro i _
    exact sub_ne_zero.mpr (fun hh => hb ⟨i, Subtype.ext hh.symm⟩)
  let E := insert 0 (Inv.inv '' P.rootSet ℂ)
  refine ⟨E, ((rootSet_finite _ _).image _).insert _, ?_⟩
  intro t x ht hat he
  have ht0 : t ≠ 0 := fun h => ht (h.symm ▸ mem_insert _ _)
  have hp : aeval t⁻¹ P ≠ 0 := fun h =>
    ht (mem_insert_of_mem _ ⟨_, (mem_rootSet_of_ne hP).mpr h, inv_inv t⟩)
  let z : Coeff := ⟨t⁻¹, (algebraicClosure ℚ ℂ).inv_mem (mem_algebraicClosure_iff.mpr hat)⟩
  let Q := chart F a (C z) X
  have hQ : Q ≠ 0 := by
    have h : aeval (b : ℂ) Q = aeval t⁻¹ P := by
      simp only [P, Q, chart_eval, aeval_X, aeval_C]
      rfl
    intro hq
    rw [hq, map_zero] at h
    exact hp h.symm
  have hx : IsAlgebraic Coeff x := by
    refine ⟨Q, hQ, ?_⟩
    simp only [Q, chart_eval, aeval_X, aeval_C]
    change (∏ i, (x - F.a i)) - t⁻¹ * MvPolynomial.aeval ![t⁻¹, x, 1] F.Q = 0
    have h := he ht0 1
    simp only [one_mul] at h
    rw [← h, ← mul_assoc, inv_mul_cancel₀ ht0, one_mul, sub_self]
  by_contra h
  exact Transcendental.algebraicClosure h hx

end
end ZilberPink.Legendre.CM.PoleLimits

/-!
## Height and degree on an auxiliary plane correspondence

The relation may have complex coefficients. Only algebraic
pairs outside the finitely many degenerate fibers are considered.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Precision Precision.LineApprox ConjugateCount
open private finite_degenerate from ZilberPink.PointBounds.ScalarHeight
open private cost_of_scalar binary_iff from ZilberPink.PlaneCurves.Transport
noncomputable section

/-- A field for the second value gives a field for the first with
linear bounds on degree and absolute logarithmic height. -/
def Transfers (C : ℝ) (x t : ℂ) : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (s : K), (s : ℂ) = t →
    ∃ (J : IntermediateField ℚ ℂ) (_ : NumberField J) (w : J),
      (w : ℂ) = x ∧ (Module.finrank ℚ J : ℝ) ≤ C * Module.finrank ℚ K ∧
        absoluteHeight w ≤ C * (1 + absoluteHeight s)

theorem plane_transfer {p : PrimeChart.Pol 2} (hp : p ≠ 0) :
    ∃ (C : ℝ) (E : Set ℂ), 1 ≤ C ∧ E.Finite ∧ ∀ x t : ℂ,
      IsAlgebraic ℚ x → t ∉ E → MvPolynomial.eval ![x, t] p = 0 → Transfers C x t := by
  obtain ⟨D, hD⟩ := algebraic_fiber_cost (n := 1) {p}
  let E := {v : ℂ | ∀ a : ℂ, IsAlgebraic ℚ a → MvPolynomial.eval ![a, v] p = 0}
  let L := D * Module.finrank ℚ Gaussian.field
  let C : ℝ := 1 + L + 2 * D
  have h₁ : (L:ℝ) ≤ C := by unfold C; linarith [Nat.cast_nonneg (α := ℝ) D]
  have h₂ : 2 * (D:ℝ) ≤ C := by unfold C; linarith [Nat.cast_nonneg (α := ℝ) L]
  have h₃ : 1 ≤ C := by
    unfold C
    linarith [Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) D]
  refine ⟨C, E, h₃, finite_degenerate hp, fun x t ha he hv K _ s hs => ?_⟩
  obtain ⟨b, hb, hc⟩ := cost_of_scalar K s
  rw [hs] at hc
  have he' : ¬∀ a : ℂ, IsAlgebraic ℚ a → MvPolynomial.eval ![a, t] p = 0 := he
  push Not at he'
  obtain ⟨a, ha', hn⟩ := he'
  have heq (u : ℂ) : Fin.cons u (fun _ : Fin 1 => t) = ![u, t] := by
    ext i; fin_cases i <;> rfl
  obtain ⟨J, hJ, _, hx, hd, hh⟩ := hD hc ha (by rintro _ rfl; rwa [heq])
    ⟨a, ha', p, mem_singleton _, by rwa [heq]⟩
  letI := hJ
  let w : J := ⟨x, hx 0⟩
  have hs' : 0 ≤ absoluteHeight s := by unfold absoluteHeight; positivity
  refine ⟨J, hJ, w, rfl, ?_, ?_⟩
  · have hdeg : (Module.finrank ℚ J : ℝ) ≤ L * (Module.finrank ℚ K:ℝ) := by
      rw [←mul_assoc] at hd
      exact_mod_cast hd
    exact hdeg.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
  have hh' := (binary_iff w _).mp (hh J le_rfl (fun _ => w) rfl 0)
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ (D*(1+b):ℕ) * Real.log 2 := hh'
    _ ≤ (D:ℝ) * (2*(1+absoluteHeight s)) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ C * (1+absoluteHeight s) := by
      rw [←mul_assoc, mul_comm (D:ℝ)]
      exact mul_le_mul_of_nonneg_right h₂ (by positivity)

theorem both_transfers {p : PrimeChart.Pol 2} (hp : p ≠ 0) :
    ∃ (A B : ℝ) (E F : Set ℂ), 1 ≤ A ∧ 1 ≤ B ∧ E.Finite ∧ F.Finite ∧ ∀ x t : ℂ,
      IsAlgebraic ℚ x → IsAlgebraic ℚ t → x ∉ E → t ∉ F → MvPolynomial.eval ![x, t] p = 0 →
      Transfers A x t ∧ Transfers B t x := by
  let j := Equiv.swap (0:Fin 2) 1
  have hq : MvPolynomial.rename j p ≠ 0 := by
    intro h
    apply hp
    exact MvPolynomial.rename_injective j j.injective (h.trans (map_zero _).symm)
  obtain ⟨A, F, hA, hF, ha⟩ := plane_transfer hp
  obtain ⟨B, E, hB, hE, hb⟩ := plane_transfer hq
  refine ⟨A, B, E, F, hA, hB, hE, hF, fun x t hx ht he hf h => ⟨ha x t hx hf h, hb t x ht he ?_⟩⟩
  rw [MvPolynomial.eval_rename]
  have hswap : ![t, x] ∘ j = ![x, t] := by ext i; fin_cases i <;> simp [j]
  rwa [hswap]

open Factors DisjointCusp TriangleCusp AffineLine ModelObj IncidenceCount

variable {k : ℕ} {Y : Subvariety (power k).X} {i u v : Fin k}

theorem finite_invariant_complex (hd : sdim Y ≤ 1) (hi : ¬ConstantSlot Y i) (H : ℝ) (e : ℕ) :
    {x ∈ DisjointCusp.below (TriangleCusp.joint k).V Y | polyHeight H e (invariant x i)}.Finite := by
  let U := fun j => usual.variation.pullback (origin.slot_regular line k j)
  have hU : ∀ j, (U j).IsElliptic := fun _ => ⟨rfl, Equiv.refl _, rfl⟩
  have he : ellipticSum hU = TriangleCusp.joint k := by
    unfold ellipticSum Factors.joint TriangleCusp.joint ModelObj.joint ModelObj.slotList
    rw [List.ofFn_eq_map]
    rfl
  rw [←he]
  exact finite_scalar_below_complex (B := power k) hd hU
    (regular_jMap.comp (origin.slot_regular line k i)) hi H e

/-- If a finite-to-one assignment of algebraic values has a
polylogarithmic height bound in the Hecke index, a plane
relation transfers that bound to a moving invariant. -/
theorem finite_of_auxiliary_height (hd : sdim Y ≤ 1) (hi : ¬ConstantSlot Y i)
    {S : Set (power k).X} (hS : S ⊆ DisjointCusp.below (TriangleCusp.joint k).V Y)
    (t : (power k).X → ℂ) (hf : ∀ w, {x ∈ S | t x = w}.Finite)
    {p : PrimeChart.Pol 2} (hp : p ≠ 0) (hr : ∀ x ∈ S, MvPolynomial.eval ![invariant x i, t x] p = 0)
    (hmatch : ∀ x ∈ S, relatedJ (invariant x u) (invariant x v))
    (ha : ∀ x ∈ S, IsAlgebraic ℚ (invariant x i) ∧ IsAlgebraic ℚ (invariant x u) ∧ IsAlgebraic ℚ (t x))
    {C : ℝ} (hC : 0 ≤ C) (e : ℕ)
    (ht : ∀ x ∈ S, ∀ {N : ℕ}, 0 < N → CM.Correspondence N (invariant x u) (invariant x v) →
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (w : K), (w:ℂ) = t x →
        absoluteHeight w ≤ C * (1 + Real.log (N:ℝ))^e) :
    S.Finite := by
  obtain ⟨A, B, E, F, hA, hB, hE, hF, hab⟩ := both_transfers hp
  obtain ⟨L, b, hL, hl⟩ := curve_index_all hd hi u v
  have hA' := zero_le_one.trans hA
  have hB' := zero_le_one.trans hB
  obtain ⟨M, hM, hm⟩ := absorb_polylog hL (show 0 ≤ A*(1+C) by positivity) b e
  let R := (⋃ w ∈ E, {x ∈ (Y : Set (power k).X) | invariant x i = w}) ∪
    ⋃ w ∈ F, {x ∈ S | t x = w}
  have hR : R.Finite := (hE.biUnion fun w _ => finite_invariant_fiber hd hi w).union (hF.biUnion fun w _ => hf w)
  refine (hR.union (finite_invariant_complex hd hi (M*A*B) 1)).subset ?_
  intro x hx
  by_cases hex : x ∈ R
  · exact Or.inl hex
  have hx' := hS hx
  have hE' : invariant x i ∉ E := fun he => hex (.inl (mem_iUnion₂.mpr ⟨_, he, hx'.1, rfl⟩))
  have hF' : t x ∉ F := fun he => hex (.inr (mem_iUnion₂.mpr ⟨_, he, hx, rfl⟩))
  obtain ⟨hai, hau, hat⟩ := ha x hx
  obtain ⟨h₁, h₂⟩ := hab _ _ hai hat hE' hF' (hr x hx)
  let K := IntermediateField.adjoin ℚ {invariant x i}
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hai.isIntegral
  have : NumberField K := NumberField.of_module_finite ℚ K
  let z : K := ⟨_, IntermediateField.mem_adjoin_simple_self ℚ (invariant x i)⟩
  obtain ⟨J, hJ, w, hw, hj, _⟩ := h₂ K z rfl
  letI := hJ
  obtain ⟨T, hT, y, hy, hdT, hh⟩ := h₁ J w hw
  letI := hT
  obtain ⟨N, hN, hc, hb⟩ := hl x hx'.1 hau (hmatch x hx) T y hy
  have hn : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr hN
  let Q := (1 + Real.log (N:ℝ))^e
  have hQ : 1 ≤ Q := one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hn))
  have hw' : absoluteHeight w ≤ C*Q := ht x hx hN hc J w hw
  have hh' : absoluteHeight y ≤ A*(1+C)*Q := by
    rw [mul_assoc, add_mul, one_mul]
    exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add hQ hw') hA')
  have hd' : (Module.finrank ℚ T:ℝ) ≤ A*(B*Module.finrank ℚ K) :=
    hdT.trans (mul_le_mul_of_nonneg_left hj hA')
  have hheight := (hm _ _ _ (Nat.one_le_cast.mpr Module.finrank_pos)
    (by unfold absoluteHeight; positivity) hn hb hh').1
  have hc' : absoluteHeight y ≤ (M*A*B) * ((minpoly ℚ (invariant x i)).natDegree:ℝ)^1 := by
    rw [pow_one, ←IntermediateField.adjoin.finrank hai.isIntegral, mul_assoc, mul_assoc]
    exact hheight.trans (mul_le_mul_of_nonneg_left hd' hM)
  exact .inr ⟨hx', hai, height_of_field T y hy hc'⟩

end
end ZilberPink.Legendre.ModularValuation

/-!
## A pole test for simultaneous Hecke matches on complex curves

The auxiliary parameter only needs finite fibers. Its equations
can come from a cover of the curve. Finitely many missing points
can be assigned the value zero, where the equations are vacuous.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp ConjugateCount ModelObj IncidenceCount
open Precision.LineApprox CM.PoleLimits
noncomputable section
variable {k : ℕ} {Y : Subvariety (power k).X} {i j u v : Fin k}

/-- Above poles of the auxiliary parameter the first invariant
diverges, the second has integral limits, and the two other
invariants have algebraic limits satisfying the separation criterion. -/
def AuxiliaryLimits (Y : Subvariety (power k).X) (i j u v : Fin k) : Prop :=
  ∃ (t : (power k).X → ℂ) (Z H F G : Fiber),
    (∀ w, {x ∈ (Y : Set (power k).X) | t x = w}.Finite) ∧
    (∀ a, Z.a a = 0) ∧ (∀ a, IsIntegral ℤ (H.a a)) ∧
    (∀ a, IsAlgebraic ℚ (F.a a)) ∧ (∀ b, IsAlgebraic ℚ (G.a b)) ∧
    (∀ a b, CM.Disk.LimitPair (F.a a) (G.a b)) ∧
    ∀ x ∈ (Y : Set (power k).X), invariant x i ≠ 0 →
      Z.On (t x) (invariant x i)⁻¹ ∧ H.On (t x) (invariant x j) ∧
      F.On (t x) (invariant x u) ∧ G.On (t x) (invariant x v)

private theorem algebraic_of_scaled {t : ℂ} {D : ℕ} (hD : 0 < D) (h : IsIntegral ℤ ((D:ℂ)*t)) :
    IsAlgebraic ℚ t := by
  have h₁ : IsIntegral ℚ ((D:ℂ)*t) := h.tower_top
  have h₂ : IsIntegral ℚ (D:ℂ) := by simpa using isIntegral_algebraMap (A := ℂ) (x := (D:ℚ))
  have h₃ := h₂.inv.mul h₁
  rw [←mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hD.ne'), one_mul] at h₃
  exact h₃.isAlgebraic

/-- No field of definition of the input or of the auxiliary
parameter is required. -/
theorem AuxiliaryLimits.finite (h : AuxiliaryLimits Y i j u v) (hd : sdim Y ≤ 1)
    (hi : ¬ConstantSlot Y i) (huv : u ≠ v) (hr : (TriangleCusp.joint k).V.data.a Y = k) :
    {x ∈ matchedLoss Y i j | relatedJ (invariant x u) (invariant x v)}.Finite := by
  obtain ⟨t, Z, H, F, G, hfiber, hZ, hH, hF, hG, hdep, h⟩ := h
  obtain ⟨P, hP, hrel⟩ := Z.auxiliary_relation hZ
  obtain ⟨D, hD, hden⟩ := Z.denominator_aux H hZ hH
  obtain ⟨C, b, hC, hbound⟩ := curve_bound hd huv hr t hF hG monotone_id (limit_separation hF hG hdep)
  obtain ⟨E, hE, he⟩ := Z.algebraic_off (fun a => by rw [hZ a]; exact isAlgebraic_zero)
  obtain ⟨U, hU, hu⟩ := F.algebraic_off hF
  let R := {x ∈ (Y : Set (power k).X) | invariant x i = 0} ∪
    ⋃ w ∈ insert 0 (E ∪ U), {x ∈ (Y : Set (power k).X) | t x = w}
  have hR : R.Finite := (finite_invariant_fiber hd hi 0).union
    (((hE.union hU).insert 0).biUnion (fun w _ => hfiber w))
  let S := {x ∈ matchedLoss Y i j | relatedJ (invariant x u) (invariant x v)}
  have hx₀ (x) (hx : x ∈ S \ R) : invariant x i ≠ 0 := fun e => hx.2 (.inl ⟨hx.1.1.1.1, e⟩)
  have ht₀ (x) (hx : x ∈ S \ R) : t x ∉ insert 0 (E ∪ U) :=
    fun he => hx.2 (.inr (mem_iUnion₂.mpr ⟨t x, he, hx.1.1.1.1, rfl⟩))
  have hclear (x) (hx : x ∈ S \ R) : IsIntegral ℤ ((D:ℂ) * t x) := by
    obtain ⟨h₁, h₂, _, _⟩ := h x hx.1.1.1.1 (hx₀ x hx)
    exact hden (hx₀ x hx) h₁ h₂ hx.1.1.2
  have ha (x) (hx : x ∈ S \ R) :
      IsAlgebraic ℚ (invariant x i) ∧ IsAlgebraic ℚ (invariant x u) ∧ IsAlgebraic ℚ (t x) := by
    obtain ⟨h₁, _, h₂, _⟩ := h x hx.1.1.1.1 (hx₀ x hx)
    have hat := algebraic_of_scaled hD (hclear x hx)
    have hai := he (fun h => ht₀ x hx (.inr (.inl h))) hat h₁
    have hau := hu (fun h => ht₀ x hx (.inr (.inr h))) hat h₂
    exact ⟨by simpa using hai.isIntegral.inv.isAlgebraic, hau, hat⟩
  have hD' : 0 ≤ Real.log (D:ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hD)
  have hf : (S \ R).Finite := by
    apply finite_of_auxiliary_height hd hi (fun _ hx => hx.1.1.1) t
      (fun a => (hfiber a).subset (fun _ hx => ⟨hx.1.1.1.1.1, hx.2⟩)) hP
      (fun x hx => hrel (hx₀ x hx) (fun e => ht₀ x hx (.inl e)) (h x hx.1.1.1.1 (hx₀ x hx)).1)
      (fun _ hx => hx.1.2) ha (show 0 ≤ Real.log (D:ℝ) + C by linarith) b
    intro x hx N hN hm K _ w hw
    have hL : 1 ≤ (1+Real.log (N:ℝ))^b := one_le_pow₀
      (le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr hN)))
    obtain ⟨_, _, h₁, h₂⟩ := h x hx.1.1.1.1 (hx₀ x hx)
    have hb := hbound x hx.1.1.1.1 (ha x hx).2.2 (ha x hx).2.1 h₁ h₂ hN hm
    have hd := hclear x hx
    rw [←hw] at hb hd
    exact (height_of_orbit K w hD hd (mul_nonneg (zero_le_one.trans hC) (zero_le_one.trans hL)) hb).trans
      (by rw [add_mul]; exact add_le_add_left (le_mul_of_one_le_right hD' hL) _)
  exact (hf.union hR).subset (fun x hx => by
    by_cases hr : x ∈ R
    · exact Or.inr hr
    exact Or.inl ⟨hx, hr⟩)

end
end ZilberPink.Legendre.ModularValuation
