import ZilberPink.RationalCurves.Weights
import ZilberPink.Reciprocal.Archimedean
import ZilberPink.HeckeRatio.Matches

/-!
# A height bound at Hecke matches on balanced product curves
-/

/-!
## A weight on a modular pair satisfying a product equation

The shifted invariants satisfy P(x)Q(y) = c. Monicity and the
Hecke relation force both to be integral. If P and Q have the
same degree d, a d-th root of Q(y) compensates for the
difference in the sizes of x and y at every complex place.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget.BalancedProduct

open Polynomial
noncomputable section

variable {P Q : Polynomial ℤ} {x y : ℂ}

theorem map_value (σ : ℂ ≃+* ℂ) (x : ℂ) (P : Polynomial ℤ) :
    σ (aeval x P) = aeval (σ x) P := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | monomial n a => simp [aeval_monomial]

theorem mem_value (R : Subring ℂ) (hx : x ∈ R) (P : Polynomial ℤ) : aeval x P ∈ R := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact R.add_mem hf hg
  | monomial n a =>
    rw [aeval_monomial]
    exact R.mul_mem (intCast_mem R _) (R.pow_mem hx _)

theorem monic_equation {R : Type*} [CommRing R] [Nontrivial R] [Algebra R ℂ]
    (hp : P.Monic) (hd : 0 < P.natDegree) (t : R) (ht : aeval x P = algebraMap R ℂ t) :
    ∃ F : Polynomial R, F.Monic ∧ F.natDegree = P.natDegree ∧ aeval x F = 0 := by
  let f := algebraMap ℤ R
  have h : (C t).natDegree < (P.map f).natDegree := by rwa [natDegree_C, hp.natDegree_map]
  refine ⟨P.map f - C t, (hp.map _).sub_of_left (degree_lt_degree h),
    (natDegree_sub_eq_left_of_natDegree_lt h).trans (hp.natDegree_map _), ?_⟩
  rw [map_sub, aeval_C, ←ht, aeval_def, eval₂_map]
  have he : (algebraMap R ℂ).comp f = algebraMap ℤ ℂ := Subsingleton.elim _ _
  rw [he, ←aeval_def, sub_self]

theorem mem_of_value (R : Subring ℂ) [IsIntegrallyClosedIn R ℂ]
    (hp : P.Monic) (hd : 0 < P.natDegree) (h : aeval x P ∈ R) : x ∈ R := by
  obtain ⟨F, hm, _, he⟩ := monic_equation hp hd (⟨_, h⟩ : R) rfl
  exact Subring.isIntegrallyClosedIn_iff.mp inferInstance ⟨F, hm, he⟩

theorem integral (hp : P.Monic) (hq : Q.Monic) (hd : 0 < P.natDegree) (he : 0 < Q.natDegree)
    {c : ℤ} (h : aeval x P * aeval y Q = (c : ℂ)) {N : ℕ} (hn : 0 < N)
    (hm : Correspondence N (x+768) (y+768)) : IsIntegral ℤ x := by
  change x ∈ (integralClosure ℤ ℂ).toSubring
  by_contra hbad
  obtain ⟨V, _, hx⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hbad
  let R := V.toSubring
  have : IsIntegrallyClosedIn R ℂ := inferInstanceAs (IsIntegrallyClosedIn V ℂ)
  have hy : y ∉ R := by
    intro hv
    have he := (ModularValuation.correspondence_iff R hn hm).mpr (R.add_mem hv (natCast_mem R 768))
    exact hx (by simpa using R.sub_mem he (natCast_mem R 768))
  have hu : aeval y Q ∉ R := fun hh => hy (mem_of_value R hq he hh)
  have hi := (V.mem_or_inv_mem (aeval y Q)).resolve_left hu
  have hne : aeval y Q ≠ 0 := fun hh => hu (hh.symm ▸ R.zero_mem)
  apply hx
  apply mem_of_value R hp hd
  rw [←mul_div_cancel_right₀ (aeval x P) hne, h, div_eq_mul_inv]
  exact R.mul_mem (intCast_mem R _) hi

private theorem max_norm_pow (x : ℂ) (d : ℕ) :
    max ‖x^d‖ 1 = (max ‖x‖ 1)^d := by
  rw [norm_pow]
  rcases le_total ‖x‖ 1 with h|h
  · rw [max_eq_right h, one_pow, max_eq_right (pow_le_one₀ (norm_nonneg _) h)]
  rw [max_eq_left h, max_eq_left (one_le_pow₀ h)]

theorem compare (P : Polynomial ℤ) (hm : P.Monic) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℂ,
      (max ‖x‖ 1)^P.natDegree ≤ C * max ‖aeval x P‖ 1 ∧
      max ‖aeval x P‖ 1 ≤ C * (max ‖x‖ 1)^P.natDegree := by
  let F := P.map (algebraMap ℤ Coeff)
  let G : Polynomial Coeff := X^P.natDegree
  have hd : F.natDegree = G.natDegree := (hm.natDegree_map _).trans (natDegree_X_pow _).symm
  have h (A B : Polynomial Coeff) (hd : A.natDegree = B.natDegree) :
      ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℂ, max ‖aeval x A‖ 1 ≤ C * max ‖aeval x B‖ 1 := by
    obtain ⟨_, C, _, hc, h⟩ := rational_ratio_bounds A B 1 isCoprime_one_right
      (hd.le.trans (le_max_left ..))
    exact ⟨C, hc, fun x => by simpa using (h x (by simp)).2 (RingEquiv.refl ℂ)⟩
  obtain ⟨U, hu, hU⟩ := h G F hd.symm
  obtain ⟨V, hv, hV⟩ := h F G hd
  refine ⟨max U V, hu.trans (le_max_left ..), fun x => ?_⟩
  have hF : aeval x F = aeval x P := by
    rw [show F = P.map _ from rfl, aeval_def, eval₂_map, ←IsScalarTower.algebraMap_eq ℤ Coeff ℂ, ←aeval_def]
  have hG : max ‖aeval x G‖ 1 = (max ‖x‖ 1)^P.natDegree := by simp only [G, map_pow, aeval_X, max_norm_pow]
  have h₁ := hU x
  have h₂ := hV x
  rw [hF, hG] at h₁ h₂
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)),
    h₂.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))⟩

theorem weights (hp : P.Monic) (hq : Q.Monic) (hd : 0 < P.natDegree)
    (he : Q.natDegree = P.natDegree) (c : ℤ) :
    ∃ A : ℝ, ∀ {x y β : ℂ} {N : ℕ}, aeval x P * aeval y Q = (c : ℂ) →
      β^P.natDegree = aeval y Q → 0 < N → Correspondence N (x+768) (y+768) → Weights 1 A x y β := by
  obtain ⟨U, hu, hU⟩ := compare P hp
  obtain ⟨V, hv, hV⟩ := compare Q hq
  let B := max ‖(c : ℂ)‖ V
  let A := U*B
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hu (hv.trans (le_max_right ..))
  refine ⟨A, fun {x y β N} h hb hn hm => ⟨?_, ?_⟩⟩
  · intro S v h₁ _
    let R := S.toSubring
    have : IsIntegrallyClosedIn R ℂ := inferInstanceAs (IsIntegrallyClosedIn S ℂ)
    have hx := ModularValuation.mem_of_integral R (integral hp hq hd (he.symm ▸ hd) h hn hm)
    have hy : y ∈ R := by
      have hh := (ModularValuation.correspondence_iff R hn hm).mp (R.add_mem hx (natCast_mem R 768))
      simpa using R.sub_mem hh (natCast_mem R 768)
    have hr : β ∈ R := mem_of_value R (monic_X_pow P.natDegree) (by rwa [natDegree_X_pow])
      (by rw [map_pow, aeval_X, hb]; exact mem_value R hy Q)
    simp only [Nat.cast_one, one_mul]
    exact ⟨R.mul_mem h₁ hr, R.mul_mem (R.mul_mem h₁ hr) hx⟩
  intro σ
  have hb' : ‖σ β‖^P.natDegree = ‖aeval (σ y) Q‖ := by rw [←norm_pow, ←map_pow, hb, map_value]
  have he' : ‖aeval (σ x) P‖ * ‖aeval (σ y) Q‖ = ‖(c:ℂ)‖ := by
    rw [←norm_mul, ←map_value, ←map_value, ←map_mul, h, map_intCast]
  let T := (max ‖σ y‖ 1)^P.natDegree
  have ht : 1 ≤ T := one_le_pow₀ (le_max_right ..)
  have hQ : ‖aeval (σ y) Q‖ ≤ B*T := by
    have hh := (hV (σ y)).2
    rw [he] at hh
    exact ((le_max_left ..).trans hh).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  have hC : ‖(c:ℂ)‖ ≤ B*T := (le_max_left ..).trans
    (le_mul_of_one_le_right (by positivity) ht)
  have hv' : max ‖aeval (σ x) P‖ 1 * ‖aeval (σ y) Q‖ ≤ B*T := by
    rcases le_total ‖aeval (σ x) P‖ 1 with hs|hs
    · rwa [max_eq_right hs, one_mul]
    rwa [max_eq_left hs, he']
  apply le_of_pow_le_pow_left₀ hd.ne' (by positivity)
  rw [mul_pow, mul_pow, hb', mul_comm ‖aeval (σ y) Q‖]
  calc
    _ ≤ U * max ‖aeval (σ x) P‖ 1 * ‖aeval (σ y) Q‖ :=
      mul_le_mul_of_nonneg_right (hU (σ x)).1 (norm_nonneg _)
    _ ≤ A*T := by unfold A; rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hv' (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hA hd) (by positivity)

end
end ZilberPink.Legendre.CM.Node.HeckeTarget.BalancedProduct

/-!
## A cusp on a balanced product equation

At a pole of the first invariant the second tends to a root
of Q. The radical weight times the first invariant extends,
after scaling, to an analytic unit of value one. A meromorphic
branch need only meet the equation along a sequence.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget.BalancedProduct

open Filter Polynomial Pole
open scoped Topology
noncomputable section

variable {P Q : Polynomial ℤ} {X Y : ℂ → ℂ} {n : ℕ} {a : ℂ}

private theorem regular_or_pole (h : MeromorphicAt Y 0) :
    (∃ T : ℂ → ℂ, AnalyticAt ℂ T 0 ∧ Y =ᶠ[edge] T) ∨ ∃ n a, HasPole Y n a := by
  by_cases ho : meromorphicOrderAt Y 0 < 0
  · right
    lift meromorphicOrderAt Y 0 to ℤ using ne_top_of_lt ho with k hk
    have hk' : k < 0 := by exact_mod_cast ho
    let n := (-k).toNat
    have h₁ : 0 < n := by unfold n; omega
    have h₂ : -(n:ℤ) = k := by unfold n; omega
    exact ⟨n, _, (hasPole_iff h₁).mpr ⟨h, by rw [h₂, hk], rfl⟩⟩
  refine Or.inl ⟨_, ?_, h.eq_nhdsNE_toMeromorphicNFAt⟩
  apply meromorphicNFAt_toMeromorphicNFAt.meromorphicOrderAt_nonneg_iff_analyticAt.mp
  rw [←meromorphicOrderAt_congr h.eq_nhdsNE_toMeromorphicNFAt]
  exact le_of_not_gt ho

private theorem units (hx : HasPole X n a) (hp : P.Monic) :
    ∃ U H : ℂ → ℂ, AnalyticAt ℂ U 0 ∧ U 0 = 0 ∧ AnalyticAt ℂ H 0 ∧ H 0 = 1 ∧
      ∀ᶠ r in edge, U r * X r = 1 ∧ H r ≠ 0 ∧ H r = aeval (X r) P * (U r)^P.natDegree := by
  obtain ⟨hn, ha, E, hE, hE₀, he⟩ := hx
  let U := fun r : ℂ => r^n/E r
  have hU : AnalyticAt ℂ U 0 := (analyticAt_id.pow n).div hE (hE₀.trans_ne ha)
  have hu : U 0 = 0 := by simp [U, hn.ne']
  let H := fun r : ℂ => aeval (U r) (P.reflect P.natDegree)
  have hH : AnalyticAt ℂ H 0 := hU.aeval_polynomial _
  have hh : H 0 = 1 := by
    simp [H, hu, aeval_def, eval₂_at_zero, coeff_reflect, hp]
  refine ⟨U, H, hU, hu, hH, hh, ?_⟩
  filter_upwards [he,
    (hE.continuousAt.eventually_ne (hE₀.trans_ne ha)).filter_mono nhdsWithin_le_nhds,
    (hH.continuousAt.eventually_ne (hh.trans_ne one_ne_zero)).filter_mono nhdsWithin_le_nhds] with r he hE hH
  have hi : U r * X r = 1 := by
    rw [show U r = r^n/E r from rfl, div_mul_eq_mul_div, mul_comm (r^n), ←he, div_self hE]
  have hn : X r ≠ 0 := by intro h; simp [h] at hi
  have he : U r = (X r)⁻¹ := eq_inv_of_mul_eq_one_left hi
  letI := invertibleOfNonzero hn
  have ht : aeval (X r)⁻¹ (P.reflect P.natDegree) * (X r)^P.natDegree = aeval (X r) P :=
    eval₂_reflect_mul_pow (algebraMap ℤ ℂ) (X r) _ P le_rfl
  refine ⟨hi, hH, ?_⟩
  unfold H
  rw [he, ←ht, mul_assoc, ←mul_pow, mul_inv_cancel₀ hn, one_pow, mul_one]

theorem target_limit (hx : HasPole X n a) (hy : MeromorphicAt Y 0)
    (hp : P.Monic) (hq : Q.Monic) (hd : 0 < P.natDegree) {c : ℂ}
    (hf : ∃ᶠ r in edge, aeval (X r) P * aeval (Y r) Q = c) :
    ∃ T : ℂ → ℂ, AnalyticAt ℂ T 0 ∧ Y =ᶠ[edge] T ∧ aeval (T 0) Q = 0 := by
  obtain ⟨U, H, hU, hu, hH, hh, h⟩ := units hx hp
  have hf' : ∃ᶠ r in edge, H r * aeval (Y r) Q = c*(U r)^P.natDegree :=
    (hf.and_eventually h).mono fun r ⟨hf, _, _, hr⟩ => by rw [hr, mul_right_comm, hf]
  rcases regular_or_pole hy with ⟨T, hT, he⟩|⟨m, b, hb⟩
  · refine ⟨T, hT, he, ?_⟩
    have h' : ∃ᶠ r in edge, H r * aeval (T r) Q = c*(U r)^P.natDegree :=
      (hf'.and_eventually he).mono fun r ⟨hr, he⟩ => he ▸ hr
    have he' := (((hH.fun_mul (hT.aeval_polynomial Q)).frequently_eq_iff_eventually_eq
      (analyticAt_const.fun_mul (hU.fun_pow _))).mp h').self_of_nhds
    simpa [hu, hh, hd.ne'] using he'
  obtain ⟨V, G, hV, hv, hG, hg, h'⟩ := units hb hq
  have ht : ∃ᶠ r in edge, H r * G r = c*(U r)^P.natDegree*(V r)^Q.natDegree :=
    (hf'.and_eventually h').mono fun r ⟨hf, _, _, hr⟩ => by rw [hr, ←mul_assoc, hf]
  have he := (((hH.fun_mul hG).frequently_eq_iff_eventually_eq
    ((analyticAt_const.fun_mul (hU.fun_pow _)).fun_mul (hV.fun_pow _))).mp ht).self_of_nhds
  simp [hu, hh, hg, hd.ne'] at he

theorem weight_unit (hx : HasPole X n a) (hp : P.Monic) (hd : 0 < P.natDegree)
    {c : ℤ} (hc : c ≠ 0) :
    ∃ (b : ℂ) (W : ℂ → ℂ), IsAlgebraic ℚ b ∧ AnalyticAt ℂ W 0 ∧ W 0 = 1 ∧
      ∀ᶠ r in edge, ∀ z : ℂ, aeval (X r) P * z = (c:ℂ) →
        ∃ β : ℂ, β^P.natDegree = z ∧ W r = b*β*(X r+768) := by
  obtain ⟨U, H, hU, hu, hH, hh, h⟩ := units hx hp
  let d := P.natDegree
  let u := (c:ℂ)^((d:ℂ)⁻¹)
  have he : u^d = (c:ℂ) := Complex.cpow_nat_inv_pow _ hd.ne'
  have hn : u ≠ 0 := by
    intro hf
    rw [hf, zero_pow hd.ne'] at he
    exact hc (by exact_mod_cast he.symm)
  have ha : IsIntegral ℤ u := IsIntegral.of_pow hd (he.symm ▸ isIntegral_algebraMap (A := ℂ) (x := c))
  let R := fun r => (H r)^((d:ℂ)⁻¹)
  have hR : AnalyticAt ℂ R 0 := hH.cpow analyticAt_const (by simp [hh])
  have hr : R 0 = 1 := by simp [R, hh]
  let W := fun r => (1+768*U r)/R r
  have hW : AnalyticAt ℂ W 0 :=
    (analyticAt_const.add (analyticAt_const.mul hU)).div hR (hr.trans_ne one_ne_zero)
  refine ⟨u⁻¹, W, (show IsIntegral ℚ u from ha.tower_top).isAlgebraic.inv, hW, by simp [W, hu, hr], ?_⟩
  filter_upwards [h] with r h
  intro z hz
  have he' : (R r)^d = H r := Complex.cpow_nat_inv_pow _ hd.ne'
  refine ⟨u*U r/R r, ?_, ?_⟩
  · rw [div_pow, mul_pow, he, he', div_eq_iff h.2.1, h.2.2, ←hz]
    ring
  unfold W
  rw [←mul_div_assoc, ←mul_assoc, inv_mul_cancel₀ hn, one_mul, div_mul_eq_mul_div, mul_add, h.1, mul_comm (U r)]

end
end ZilberPink.Legendre.CM.Node.HeckeTarget.BalancedProduct

/-!
## The archimedean height bound on a product equation

Only the weight requires an extension of the field. Its degree
cost is at most the common polynomial degree, even at a
multiple root of the target polynomial.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget.BalancedProduct

open Polynomial Filter Set Coordinates ModelObj TriangleCusp Pole
noncomputable section

variable {P Q : Polynomial ℤ} {c : ℤ}

def Bound (k : ℕ) (x y : ℂ) : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] {N : ℕ},
    x ∈ K → y ∈ K → 0 < N → Correspondence N (x+768) (y+768) → x+768 ∉ Andre.singular →
    Real.log (max ‖x‖ 1) ≤ k*(cost K N)^k

theorem Bound.mono {k l : ℕ} {x y : ℂ} (h : Bound k x y) (hk : k ≤ l) : Bound l x y := by
  intro K _ N hx hy hn hm ho
  have hv := cost_one K hn
  exact (h K hx hy hn hm ho).trans (mul_le_mul (Nat.cast_le.mpr hk)
    (pow_le_pow_right₀ hv hk) (by positivity) (Nat.cast_nonneg _))

private theorem of_bounded (L : ℝ) : ∃ k, ∀ x y, ‖x‖ ≤ L → Bound k x y := by
  obtain ⟨k, hk⟩ := exists_nat_ge (max L 1)
  refine ⟨k, fun x y h K _ _ _ _ hn _ _ => ?_⟩
  exact (Real.log_le_self (zero_le_one.trans (le_max_right ..))).trans
    (((max_le_max_right 1 h).trans hk).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (cost_one K hn))))

private theorem at_pole (hp : P.Monic) (hq : Q.Monic) (hd : 0 < P.natDegree)
    (he : Q.natDegree = P.natDegree) (hc : c ≠ 0) {X Y : ℂ → ℂ} {n : ℕ} {a : ℂ}
    (hx : HasPole X n a) (hy : MeromorphicAt Y 0)
    (hf : ∃ᶠ r in edge, aeval (X r) P * aeval (Y r) Q = (c:ℂ)) :
    ∃ k, ∀ᶠ r in edge, aeval (X r) P * aeval (Y r) Q = (c:ℂ) → Bound k (X r) (Y r) := by
  obtain ⟨A, hA⟩ := weights hp hq hd he c
  obtain ⟨T, hT, ht, ht'⟩ := target_limit hx hy hp hq hd hf
  obtain ⟨b, W, hb, hW, hw, hw'⟩ := weight_unit hx hp hd hc
  have hi : IsIntegral ℤ (T 0) := ⟨Q, hq, ht'⟩
  have hs : IsAlgebraic ℚ (T 0+768) := (show IsIntegral ℚ (T 0) from hi.tower_top).isAlgebraic.add
    (mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).natCast_mem 768))
  obtain ⟨k, hk⟩ := mixed_limit hx (T := fun r => T r+768) (hT.add analyticAt_const)
    (algebraic_measure hs) hW hw hb (by decide : 0 < 1) A
  let m := k*P.natDegree^k
  refine ⟨m, ?_⟩
  filter_upwards [ht, hw', hk] with r ht hw hk
  intro h K _ N hx hy hn hm ho
  obtain ⟨β, hβ, hW⟩ := hw _ h
  let v : K := ⟨aeval (Y r) Q, mem_value K.toSubring hy Q⟩
  obtain ⟨L, hL, hKL, hβ', hdeg, _⟩ := root_field_height v hd hβ
  letI := hL
  have hl : cost L N ≤ (P.natDegree:ℝ)*cost K N := by
    unfold cost
    rw [←mul_assoc, ←Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdeg)
      (by have := Real.log_nonneg (Nat.one_le_cast.mpr hn : (1:ℝ) ≤ N); positivity)
  have hv := cost_one L hn
  calc
    _ ≤ k*(cost L N)^k := hk L _ _ N (hKL hx) (hKL hy) hβ' (by rw [ht]) hW (hA h hβ hn hm) hn hm ho
    _ ≤ k*((P.natDegree:ℝ)*cost K N)^k := by gcongr
    _ = (m:ℝ)*(cost K N)^k := by rw [show m = k*P.natDegree^k from rfl, Nat.cast_mul, Nat.cast_pow, mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (cost_one K hn)
      (Nat.le_mul_of_pos_right k (pow_pos hd _))) (Nat.cast_nonneg _)

private theorem on_curve (hp : P.Monic) (hq : Q.Monic) (hd : 0 < P.natDegree)
    (he : Q.natDegree = P.natDegree) (hc : c ≠ 0) {Z : Subvariety (target 2).X} (hz : sdim Z ≤ 1) :
    ∃ k, ∀ x y : ℂ, into ![x+768, y+768] ∈ (Z : Set _) →
      aeval x P * aeval y Q = (c:ℂ) → Bound k x y := by
  let S := fun k => {w | aeval (Pole.shifted w 0) P * aeval (Pole.shifted w 1) Q = (c:ℂ) →
    Bound k (Pole.shifted w 0) (Pole.shifted w 1)}
  have hm : Monotone S := fun i j h w hw he => (hw he).mono h
  have ha (w : (target 2).X) : ∃ k, w ∈ S k := by
    obtain ⟨k, h⟩ := of_bounded ‖Pole.shifted w 0‖
    exact ⟨k, fun _ => h _ _ le_rfl⟩
  have hb (g : ℂ → (target 2).X) (_ : ∀ t, g t ∈ (Z : Set _))
      (hg : (target 2).M.MeromorphicCurveAt g 0) : ∃ k, ∀ᶠ t in edge, g t ∈ S k := by
    let u := fun i t => Pole.shifted (g t) i
    have hu (i : Fin 2) : MeromorphicAt (u i) 0 :=
      (hg.chart (0:Fin 3) i.succ).sub (MeromorphicAt.const _ _)
    by_cases h : ∃ᶠ r in edge, aeval (u 0 r) P * aeval (u 1 r) Q = (c:ℂ)
    swap
    · exact ⟨0, (not_frequently.mp h).mono fun _ hh hg => (hh hg).elim⟩
    rcases bounded_or_pole (hu 0) with ⟨T, hT⟩|⟨n, a, ha⟩
    · obtain ⟨k, h⟩ := of_bounded T
      exact ⟨k, hT.mono fun _ ht _ => h _ _ ht⟩
    exact at_pole hp hq hd he hc ha (hu 1) h
  obtain ⟨k, hk⟩ := BranchBounds.curve (A := target 2) hm ha hb hz
  refine ⟨k, fun x y h => ?_⟩
  simpa only [S, mem_setOf_eq, shifted_into, Matrix.cons_val_zero, Matrix.cons_val_one] using hk h

theorem archimedean (hp : P.Monic) (hq : Q.Monic) (hd : 0 < P.natDegree)
    (he : Q.natDegree = P.natDegree) (hc : c ≠ 0) :
    ∃ k, ∀ x y : ℂ, aeval x P * aeval y Q = (c:ℂ) → Bound k x y := by
  let F : MvPolynomial (Fin 2) Coeff := aeval (MvPolynomial.X 0) P * aeval (MvPolynomial.X 1) Q - (c : MvPolynomial (Fin 2) Coeff)
  have eval (x y : ℂ) : MvPolynomial.aeval ![x, y] F = aeval x P * aeval y Q - (c : ℂ) := by
    have hm (S : Polynomial ℤ) (i : Fin 2) :
        MvPolynomial.aeval ![x, y] (aeval (MvPolynomial.X i : MvPolynomial (Fin 2) Coeff) S) =
          aeval (![x, y] i) S := by
      induction S using Polynomial.induction_on' with
      | add f g hf hg => simp only [map_add, hf, hg]
      | monomial n t => simp [aeval_monomial]
    simp only [F, map_sub, map_mul, map_intCast, hm, Matrix.cons_val_zero, Matrix.cons_val_one]
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (P.map (algebraMap ℤ ℂ))
    (degree_ne_of_natDegree_ne (by rw [hp.natDegree_map]; exact hd.ne'))
  have hx' : aeval x P = 0 := by simpa [aeval_def, IsRoot, eval_map] using hx
  obtain ⟨T, hT, h⟩ := proper_plane_cover F ⟨x, 0, by rw [eval, hx', zero_mul, zero_sub]; simp [hc]⟩
  have hdim (Z : ↥T) : sdim Z.val ≤ 1 := by
    have ht := sdim_strictMono (target 2).smooth.1 (hT _ Z.property)
    rw [show sdim (whole (target 2).X) = 2 from AffinePrincipal.dimension _ _] at ht
    omega
  choose k hk using fun Z : ↥T => on_curve hp hq hd he hc (hdim Z)
  obtain ⟨e, he⟩ := Finite.exists_le k
  refine ⟨e, fun x y hf => ?_⟩
  obtain ⟨Z, hZ, hxy⟩ := h x y (by rw [eval, hf, sub_self])
  exact (hk ⟨Z, hZ⟩ _ _ hxy hf).mono (he _)

end
end ZilberPink.Legendre.CM.Node.HeckeTarget.BalancedProduct

/-!
## Height of an ordinary modular match on a balanced product equation

Each polynomial is monic with integer coefficients. The constant
product must be a nonzero integer. The estimate is polynomial in
the degree of the first invariant and independent of the isogeny
index. It imposes no conditions on the other moving coordinates.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget.BalancedProduct

open Polynomial Pole Precision.LineApprox ConjugateCount IncidenceCount
noncomputable section

variable {P Q : Polynomial ℤ} {c : ℤ}

def Relation (P Q : Polynomial ℤ) (c : ℤ) (x y : ℂ) : Prop :=
  aeval (x-768) P * aeval (y-768) Q = (c:ℂ)

private theorem field_bound (hq : Q.Monic) (hd : 0 < Q.natDegree) (hc : c ≠ 0) :
    ∃ D : ℕ, ∀ {x y : ℂ}, IsAlgebraic ℚ x → Relation P Q c x y →
      ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K),
        Module.finrank ℚ K ≤ D*(minpoly ℚ x).natDegree ∧ x ∈ K ∧ y ∈ K := by
  refine ⟨Q.natDegree, fun {x y} hx h => ?_⟩
  let L := IntermediateField.adjoin ℚ {x}
  have : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  have : NumberField L := NumberField.of_module_finite ℚ L
  have hx' : x ∈ L := IntermediateField.mem_adjoin_simple_self _ _
  have he : aeval (x-768) P ∈ L := mem_value L.toSubring (L.sub_mem hx' (L.natCast_mem 768)) P
  have hn : aeval (x-768) P ≠ 0 := by
    intro hz
    unfold Relation at h
    rw [hz, zero_mul] at h
    exact hc (by exact_mod_cast h.symm)
  let v : L := ⟨_, L.div_mem (L.intCast_mem c) he⟩
  have hy : aeval (y-768) Q = (v:ℂ) := (eq_div_iff hn).mpr ((mul_comm ..).trans h)
  obtain ⟨F, hm, hdeg, hf⟩ := monic_equation hq hd v hy
  obtain ⟨K, hK, hL, hy', hk⟩ := Energy.Characters.Equation.field_of_root hm hf
  rw [hdeg, mul_comm, show Module.finrank ℚ L = _ from IntermediateField.adjoin.finrank hx.isIntegral] at hk
  exact ⟨K, hK, hk, hL hx', by simpa using K.add_mem hy' (K.natCast_mem 768)⟩

private theorem subpower (hp : P.Monic) (hq : Q.Monic) (hd : 0 < P.natDegree)
    (he : Q.natDegree = P.natDegree) (hc : c ≠ 0) : SubpowerMatch (Relation P Q c) := by
  obtain ⟨k, hk⟩ := archimedean hp hq hd he hc
  intro ε _
  refine ⟨k, k, Nat.cast_nonneg _, fun K _ x y N h hn hm ho => ?_⟩
  let s := x-768
  let t := y-768
  have hs : (s:ℂ)+768 = x := sub_add_cancel _ _
  have ht : (t:ℂ)+768 = y := sub_add_cancel _ _
  have h' : aeval (s:ℂ) P * aeval (t:ℂ) Q = (c:ℂ) := h
  have hm' : Correspondence N ((s:ℂ)+768) ((t:ℂ)+768) := by rwa [hs, ht]
  have hi := integral hp hq hd (he.symm ▸ hd) h' hn hm'
  have ha : 0 ≤ k*(cost K N)^k := by have := cost_one K hn; positivity
  have hb : absoluteHeight s ≤ k*(cost K N)^k := by
    apply DiscPart.height_scaled K s 1 one_ne_zero isIntegral_one (by simpa using hi) ha
    intro σ
    rw [map_one, norm_one, one_mul, ←Real.log_le_iff_le_exp (zero_lt_one.trans_le (le_max_right ..))]
    let φ := σ.toRingHom.toRatAlgHom
    let L := K.map φ
    let g := K.equivMap φ
    have : FiniteDimensional ℚ L := g.toLinearEquiv.finiteDimensional
    have : NumberField L := NumberField.of_module_finite ℚ L
    have hcost : cost K N = cost L N := by unfold cost; rw [g.toLinearEquiv.finrank_eq]
    have hσ (v : ℂ) : σ v+768 = σ (v+768) := by rw [map_add, map_ofNat]
    have hv := hk (σ (s:ℂ)) (σ (t:ℂ)) (by rw [←map_value, ←map_value, ←map_mul, h', map_intCast])
    rw [hcost]
    exact hv L (g s).property (g t).property hn (by rw [hσ, hσ]; exact hm'.map hn σ)
      (by rw [hσ, hs]; exact ordinary_conjugate ho σ)
  exact hb.trans (le_add_of_nonneg_right (by positivity))

theorem poly_height (hp : P.Monic) (hq : Q.Monic) (hd : 0 < P.natDegree)
    (he : Q.natDegree = P.natDegree) (hc : c ≠ 0) :
    ∃ (C : ℝ) (e : ℕ), ∀ x y : ℂ, Relation P Q c x y → IsAlgebraic ℚ x →
      relatedJ x y → x ∉ Andre.singular → polyHeight C e x :=
  (subpower hp hq hd he hc).first (field_bound hq (he.symm ▸ hd) hc)

end
end ZilberPink.Legendre.CM.Node.HeckeTarget.BalancedProduct

namespace ZilberPink.IncidenceCount
noncomputable section

/-- The equation uses the shifted invariants. The relation R and
the modular match take the classical invariants as arguments. -/
def Plane.BalancedProduct (R : ℂ → ℂ → Prop) : Prop :=
  ∃ (P Q : Polynomial ℤ) (c : ℤ), P.Monic ∧ Q.Monic ∧ 0 < P.natDegree ∧
    Q.natDegree = P.natDegree ∧ c ≠ 0 ∧
      ∀ x y, R x y → Polynomial.aeval (x-768) P * Polynomial.aeval (y-768) Q = (c:ℂ)

theorem Plane.BalancedProduct.matched {R : ℂ → ℂ → Prop} (h : Plane.BalancedProduct R) :
    MatchedHeight R := by
  obtain ⟨P, Q, c, hp, hq, hd, he, hc, h⟩ := h
  obtain ⟨C, e, hf⟩ := Legendre.CM.Node.HeckeTarget.BalancedProduct.poly_height hp hq hd he hc
  exact ⟨C, e, ∅, Set.finite_empty, fun x y hr _ ha _ hm ho => .inl (hf x y (h x y hr) ha hm ho)⟩

end
end ZilberPink.IncidenceCount
