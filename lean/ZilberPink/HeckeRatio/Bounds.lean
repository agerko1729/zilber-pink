import ZilberPink.CommonPole.HeckeHeight

/-!
# Clearing the coefficients of an algebraic polynomial on a valuation ring
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget

open Polynomial
noncomputable section

abbrev Coeff := ↥(algebraicClosure ℚ ℂ)

theorem denominator (x : Coeff) : ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ ((D:ℂ)*x) := by
  have hx : IsIntegral ℚ (x:ℂ) := (mem_algebraicClosure_iff.mp x.property).isIntegral
  let K := IntermediateField.adjoin ℚ {(x:ℂ)}
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hx
  have : NumberField K := NumberField.of_module_finite ℚ _
  let t : K := ⟨x,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  obtain ⟨D,hD,_,he⟩ := ProjectiveHeight.exists_denominator t
  exact ⟨D,hD,(isIntegral_algebraMap_iff (algebraMap K ℂ).injective).mpr he⟩

theorem disk_integral (P : Polynomial Coeff) :
    ∃ D : ℕ, 0 < D ∧ ∀ (S : Subring ℂ), (integralClosure ℤ ℂ).toSubring ≤ S →
      ∀ t ∈ S, (D:ℂ)*aeval t P ∈ S := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨a,ha,h⟩ := hf
    obtain ⟨b,hb,h'⟩ := hg
    refine ⟨a*b,mul_pos ha hb,fun S hs t ht => ?_⟩
    rw [map_add,Nat.cast_mul,mul_add]
    convert S.add_mem (S.mul_mem (h S hs t ht) (natCast_mem S b))
      (S.mul_mem (natCast_mem S a) (h' S hs t ht)) using 1; ring
  | monomial n x =>
    obtain ⟨a,ha,h⟩ := denominator x
    refine ⟨a,ha,fun S hs t ht => ?_⟩
    rw [aeval_monomial,←mul_assoc]
    exact S.mul_mem (hs h) (S.pow_mem ht n)

end
end ZilberPink.Legendre.CM.Node.HeckeTarget

/-!
# Linear growth from a pure term of highest degree

If the degree-d term in the first variable is nonzero, the
first coordinate on the plane curve is at most linear in
the second at every place. Outside the unit disk and where
the first coordinate dominates, divide the equation by its
leading coefficient times the (d−1)-st power of that coordinate.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget
open MvPolynomial
noncomputable section

private abbrev Index := Fin 2 →₀ ℕ

private def rest (d m n : ℕ) (x y : ℂ) :=
  x⁻¹^(d-m-max 1 n) * (y/x)^(n-1) * (if n=0 then 1 else y)

private theorem rest_eq {d m n : ℕ} (hm : m < d) (hn : m+n ≤ d) {x : ℂ} (hx : x ≠ 0) (y : ℂ) :
    rest d m n x y * x^(d-1) = x^m*y^n := by
  unfold rest
  have he : d-1 = (d-m-max 1 n)+(n-1)+m := by omega
  rw [he,pow_add,pow_add,inv_pow,div_pow]
  by_cases h : n=0
  · subst n;simp [hx]
  rw [if_neg h,show y^n = y^(n-1)*y by rw [←pow_succ,Nat.sub_add_cancel (by omega)]]
  field_simp

private theorem two {i j : Fin 2} (h : i ≠ j) : (Finset.univ : Finset (Fin 2)) = {i,j} := by
  ext k
  simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
  omega

variable (F : MvPolynomial (Fin 2) Coeff) (i j : Fin 2) {d : ℕ}

private theorem expansion (hij : i ≠ j) (hd : 0 < d) (ht : F.totalDegree ≤ d)
    (he : F.coeff (Finsupp.single i d) ≠ 0) {x : Fin 2 → ℂ} (hx : x i ≠ 0) (h : aeval x F = 0) :
    x i = ∑ k ∈ F.support.erase (Finsupp.single i d),
      (↑(-F.coeff k / F.coeff (Finsupp.single i d)) : ℂ) * rest d (k i) (k j) (x i) (x j) := by
  let t := Finsupp.single i d
  let a := (↑(F.coeff t):ℂ)
  have ha : a ≠ 0 := fun h => he (Subtype.ext h)
  have hi (k : Index) (hk : k ∈ F.support.erase t) : k i < d ∧ k i + k j ≤ d := by
    obtain ⟨hne,hk⟩ := Finset.mem_erase.mp hk
    have hh := (le_totalDegree hk).trans ht
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),two hij,Finset.sum_pair hij] at hh
    refine ⟨?_,hh⟩
    by_contra! hg
    apply hne
    ext l
    have hl : l = i ∨ l = j := by omega
    rcases hl with rfl|rfl <;> simp [t,hij] <;> omega
  have hu : ∑ k ∈ F.support, (↑(F.coeff k):ℂ)*(x i^(k i)*x j^(k j)) = 0 := by
    rw [aeval_def,eval₂_eq'] at h
    simp only [two hij,Finset.prod_pair hij] at h
    exact h
  rw [←Finset.sum_erase_add _ _ (mem_support_iff.mpr he)] at hu
  have hv : x i^(t i)*x j^(t j) = x i^(d-1)*x i := by
    rw [←pow_succ,Nat.sub_add_cancel hd]
    simp [t,hij]
  change _ + a*(x i^(t i)*x j^(t j)) = 0 at hu
  rw [hv] at hu
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero (d-1) hx) ha)
  rw [Finset.sum_mul]
  have hs (k : Index) (hk : k ∈ F.support.erase t) :
      (↑(-F.coeff k / F.coeff t):ℂ)*rest d (k i) (k j) (x i) (x j)*(x i^(d-1)*a) =
      -((↑(F.coeff k):ℂ)*(x i^(k i)*x j^(k j))) := by
    rw [←rest_eq (hi k hk).1 (hi k hk).2 hx (x j)]
    change (- (↑(F.coeff k):ℂ) / a)*_ * _ = _
    field_simp
  rw [Finset.sum_congr rfl hs,Finset.sum_neg_distrib]
  linear_combination hu

private theorem costs (s : Finset Index) (a : Index → Coeff) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 0 ≤ C ∧ ∀ k ∈ s,
      IsIntegral ℤ ((D:ℂ)*a k) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (a k:ℂ)‖ ≤ C := by
  have hi (n : ℕ) : IsIntegral ℤ (n:ℂ) := by
    simpa using (isIntegral_algebraMap (A:=ℂ) (x:=(n:ℤ)))
  induction s using Finset.induction with
  | empty => exact ⟨1,0,by decide,le_rfl,by simp⟩
  | @insert k s _ h =>
    obtain ⟨D,C,hD,hC,h⟩ := h
    obtain ⟨E,hE,he⟩ := denominator (a k)
    obtain ⟨B,hB⟩ := ((finite_conjugates (mem_algebraicClosure_iff.mp (a k).property)).image norm).bddAbove
    refine ⟨D*E,max C B,mul_pos hD hE,hC.trans (le_max_left ..),?_⟩
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hm
    · refine ⟨?_,fun σ => (hB ⟨_,⟨σ,rfl⟩,rfl⟩).trans (le_max_right ..)⟩
      rw [Nat.cast_mul,mul_assoc]
      exact (hi D).mul he
    obtain ⟨hf,hg⟩ := h m hm
    refine ⟨?_,fun σ => (hg σ).trans (le_max_left ..)⟩
    rw [mul_comm D E,Nat.cast_mul,mul_assoc]
    exact (hi E).mul hf

private theorem bound_rest (d k l : ℕ) (σ : ℂ ≃+* ℂ) (x y : ℂ)
    (hx : max ‖σ y‖ 1 ≤ ‖σ x‖) :
    ‖σ (rest d k l x y)‖ ≤ max ‖σ y‖ 1 := by
  have ha : ‖σ x⁻¹‖ ≤ 1 := by
    rw [map_inv₀,norm_inv]
    exact inv_le_one_of_one_le₀ ((le_max_right ..).trans hx)
  have hb : ‖σ (y/x)‖ ≤ 1 := by
    rw [map_div₀,norm_div,div_le_one ((zero_lt_one.trans_le (le_max_right ..)).trans_le hx)]
    exact (le_max_left ..).trans hx
  have hc : ‖σ (if l=0 then 1 else y)‖ ≤ max ‖σ y‖ 1 := by split <;> simp
  unfold rest
  simp only [map_mul,norm_mul,map_pow,norm_pow]
  apply (mul_le_of_le_one_left (norm_nonneg _) _).trans hc
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) ha) (by positivity) (pow_le_one₀ (norm_nonneg _) hb)

theorem extreme_places (hij : i ≠ j) (hd : 0 < d) (ht : F.totalDegree ≤ d)
    (he : F.coeff (Finsupp.single i d) ≠ 0) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 1 ≤ C ∧ ∀ x : Fin 2 → ℂ, aeval x F = 0 →
      (∀ (S : ValuationSubring ℂ) (u : ℂ), u ∈ S → u*x j ∈ S → u*D*x i ∈ S) ∧
      (∀ σ : ℂ ≃+* ℂ, max ‖σ (x i)‖ 1 ≤ C * max ‖σ (x j)‖ 1) := by
  let s := F.support.erase (Finsupp.single i d)
  let a := fun k : Index => -F.coeff k / F.coeff (Finsupp.single i d)
  obtain ⟨D,C,hD,hC,h⟩ := costs s a
  let B := max 1 (s.card*C)
  have hB : 1 ≤ B := le_max_left ..
  refine ⟨D,B,hD,hB,fun x hx => ?_⟩
  let T := fun k : Index => rest d (k i) (k j) (x i) (x j)
  have hw (hi : x i ≠ 0) : x i = ∑ k ∈ s, (a k:ℂ)*T k :=
    expansion F i j hij hd ht he hi hx
  constructor
  · intro S u hu hv
    have : IsIntegrallyClosedIn S.toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn S ℂ)
    by_cases hi : u*x i ∈ S
    · rw [mul_right_comm]
      exact S.toSubring.mul_mem hi (natCast_mem S.toSubring _)
    have hu' : u ≠ 0 := fun hh => hi (by rw [hh,zero_mul]; exact S.zero_mem)
    have hn : x i ≠ 0 := fun hh => hi (by rw [hh,mul_zero];exact S.zero_mem)
    have hf := S.nonunits_subset (S.inv_mem_nonunits_iff.mpr (.inr hi))
    have hg : (x i)⁻¹ ∈ S := by
      rw [show (x i)⁻¹ = (u*x i)⁻¹*u by field_simp]
      exact S.toSubring.mul_mem hf hu
    have hj : x j/x i ∈ S := by
      rw [show x j/x i = (u*x i)⁻¹*(u*x j) by field_simp]
      exact S.toSubring.mul_mem hf hv
    rw [hw hn,Finset.mul_sum]
    apply S.toSubring.sum_mem
    intro k hk
    rw [show u*D*((a k:ℂ)*T k) = (D*(a k:ℂ))*(u*T k) by ring]
    refine S.toSubring.mul_mem (ModularValuation.mem_of_integral S.toSubring (h k hk).1) ?_
    unfold T rest
    rw [mul_left_comm]
    refine S.toSubring.mul_mem (S.toSubring.mul_mem (S.toSubring.pow_mem hg _) (S.toSubring.pow_mem hj _)) ?_
    split
    · rwa [mul_one]
    exact hv
  intro σ
  let M := max ‖σ (x j)‖ 1
  have hM : 1 ≤ M := le_max_right ..
  have hg : M ≤ B*M := le_mul_of_one_le_left (by linarith) hB
  refine max_le ?_ (hM.trans hg)
  by_cases hi : ‖σ (x i)‖ ≤ M
  · exact hi.trans hg
  have hn : x i ≠ 0 := by intro hh;rw [hh,map_zero,norm_zero] at hi;linarith
  rw [hw hn,map_sum]
  calc
    _ ≤ ∑ k ∈ s, ‖σ ((a k:ℂ)*T k)‖ := norm_sum_le ..
    _ ≤ ∑ _k ∈ s, C*M := by
      apply Finset.sum_le_sum
      intro k hk
      rw [map_mul,norm_mul]
      exact mul_le_mul ((h k hk).2 σ) (bound_rest _ _ _ _ _ _ (le_of_not_ge hi)) (by positivity) hC
    _ = s.card*C*M := by rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
    _ ≤ B*M := mul_le_mul_of_nonneg_right (le_max_right ..) (by linarith)

theorem extreme_bound (hij : i ≠ j) (hd : 0 < d) (ht : F.totalDegree ≤ d)
    (he : F.coeff (Finsupp.single i d) ≠ 0) :
    ∃ C : ℝ, ∀ x : Fin 2 → ℂ, aeval x F = 0 → ‖x i‖ ≤ C * max ‖x j‖ 1 := by
  obtain ⟨_,C,_,_,h⟩ := extreme_places F i j hij hd ht he
  exact ⟨C,fun x hx => (le_max_left ..).trans ((h x hx).2 (RingEquiv.refl ℂ))⟩

theorem integral_of_comparison {N : ℕ} {A : MatZ} {z r : ℂ}
    (hn : 0 < N) (ha : A.det = N) (hz : 0 < z.im)
    (h : ∀ (S : ValuationSubring ℂ) (v : ℂ), v ∈ S → v*Delta.J (frac A z) ∈ S →
      v*r ∈ S ∧ v*r*Delta.J z ∈ S) :
    IsIntegral ℤ (r*((N:ℂ)^12 * slash A z)) := by
  change _ ∈ (integralClosure ℤ ℂ).toSubring
  by_contra hc
  obtain ⟨S,_,hs⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hc
  have : IsIntegrallyClosedIn S.toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn S ℂ)
  let y := Delta.J (frac A z)
  by_cases he : y ∈ S
  · have hh : r ∈ S ∧ r*Delta.J z ∈ S := by simpa using h S 1 S.one_mem (by simpa using he)
    exact hs (scaled_slash_mem hn S.toSubring hz hh.1 hh.2 A ha)
  have h₀ : y ≠ 0 := fun h => he (h ▸ S.zero_mem)
  have hh := h S y⁻¹ ((S.mem_or_inv_mem y).resolve_left he)
    (show y⁻¹*y ∈ S by rw [inv_mul_cancel₀ h₀];exact S.one_mem)
  have he' := scaled_slash_J_mem hn S.toSubring hz hh.1 hh.2 A ha
  change y⁻¹*r*((N:ℂ)^12*slash A z*y) ∈ S at he'
  exact hs (by rwa [show y⁻¹*r*((N:ℂ)^12*slash A z*y) = r*((N:ℂ)^12*slash A z) by field_simp] at he')

theorem scale_of_comparison {D N : ℕ} {A : MatZ} {z : ℂ}
    (hn : 0 < N) (ha : A.det = N) (hz : 0 < z.im)
    (h : ∀ (S : ValuationSubring ℂ) (v : ℂ), v ∈ S → v*Delta.J (frac A z) ∈ S → v*D*Delta.J z ∈ S) :
    IsIntegral ℤ ((D:ℂ)*((N:ℂ)^12 * slash A z)) := by
  apply integral_of_comparison hn ha hz
  exact fun S v hv hy => ⟨S.toSubring.mul_mem hv (natCast_mem S.toSubring D),h S v hv hy⟩

theorem conjugates_of_comparison {L : ℝ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D N : ℕ} {A : MatZ} {z : ℂ}, 0 < D → 0 < N →
      A.det = N → 0 < z.im → IsAlgebraic ℚ (Delta.J z) → IsAlgebraic ℚ (Delta.J (frac A z)) →
      IsIntegral ℤ ((D:ℂ)*((N:ℂ)^12 * slash A z)) →
      (∀ σ : ℂ ≃+* ℂ, max ‖σ (Delta.J z)‖ 1 ≤ L * max ‖σ (Delta.J (frac A z))‖ 1) →
      ∀ σ : ℂ ≃+* ℂ, ‖σ ((N:ℂ)^12 * slash A z)‖ ≤ C * (N:ℝ)^12 := by
  obtain ⟨G,hG,hg⟩ := target_conjugate_bound
  refine ⟨G*L,by positivity,fun {D N A z} hD hn ha hz hx hy hu h σ => ?_⟩
  let a := Delta.J z
  let b := Delta.J (frac A z)
  let c := slash A z
  have hc : IsIntegral ℚ c := by
    have he : IsIntegral ℚ ((D:ℂ)*((N:ℂ)^12*c)) := hu.tower_top
    have hn' (d : ℕ) : IsIntegral ℚ (d : ℂ) := by
      simpa using (isIntegral_algebraMap (A := ℂ) (x := (d : ℚ)))
    have hb : IsIntegral ℚ (((D:ℂ)*(N:ℂ)^12)⁻¹) :=
      ((hn' D).mul ((hn' N).pow 12)).inv
    convert hb.mul he using 1
    have h₁ : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have h₂ : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    field_simp
  let K := IntermediateField.adjoin ℚ {a,b,c}
  have hfin : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl|rfl|rfl)
    · exact hx.isIntegral
    · exact hy.isIntegral
    exact hc)
  have : NumberField K := NumberField.of_module_finite ℚ _
  let x : K := ⟨a,IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let y : K := ⟨b,IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let v : K := ⟨c,IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have hp : 0 < A.det := by rw [ha];exact_mod_cast hn
  have hr := hg K x y v A z hp hz rfl rfl rfl (σ.toRingHom.comp (algebraMap K ℂ))
  change ‖σ c‖ * max ‖σ b‖ 1 ≤ G * max ‖σ a‖ 1 at hr
  have hm := h σ
  have h' : ‖σ c‖ ≤ G*L := by
    apply le_of_mul_le_mul_right _ (show 0 < max ‖σ b‖ 1 from zero_lt_one.trans_le (le_max_right ..))
    rw [mul_assoc]
    exact hr.trans (mul_le_mul_of_nonneg_left hm hG.le)
  rw [map_mul,map_pow,map_natCast,norm_mul,norm_pow,Complex.norm_natCast,mul_comm]
  exact mul_le_mul_of_nonneg_right h' (by positivity)

theorem plane_multiplier_bounds (hd : 0 < d) (ht : F.totalDegree ≤ d)
    (he : F.coeff (Finsupp.single 0 d) ≠ 0) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 0 < C ∧ ∀ {N : ℕ} {A : MatZ} {z : ℂ}, 0 < N →
      A.det = N → 0 < z.im → IsAlgebraic ℚ (Delta.J z) → IsAlgebraic ℚ (Delta.J (frac A z)) →
      aeval ![Delta.J z,Delta.J (frac A z)] F = 0 →
      let u := (N:ℂ)^12*slash A z
      IsIntegral ℤ ((D:ℂ)*u) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ u‖ ≤ C*(N:ℝ)^12 := by
  obtain ⟨D,L,hD,hL,h⟩ := extreme_places F 0 1 (by decide) hd ht he
  obtain ⟨C,hC,h'⟩ := conjugates_of_comparison hL
  refine ⟨D,C,hD,hC,fun {N A z} hn ha hz hx hy hu => ?_⟩
  obtain ⟨hf,hg⟩ := h _ hu
  have hh := scale_of_comparison (D:=D) hn ha hz hf
  exact ⟨hh,h' hD hn ha hz hx hy hh hg⟩

end
end ZilberPink.Legendre.CM.Node.HeckeTarget
