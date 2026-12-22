import ZilberPink.PlaneCurves.Multiplier
import ZilberPink.ModularCurves.RationalHeight

/-!
# Weights for two rational maps on the projective line

For equal degrees use the ratio of the two denominator
polynomials. Bézout, also on the chart at infinity, gives
a uniform comparison at every place.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget
open Polynomial
noncomputable section

private theorem disk_arch (P : Polynomial Coeff) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : ℂ ≃+* ℂ) (t : ℂ), ‖σ t‖ ≤ 1 → ‖σ (aeval t P)‖ ≤ C := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨a,ha,h⟩ := hf
    obtain ⟨b,hb,h'⟩ := hg
    refine ⟨a+b,add_nonneg ha hb,fun σ t ht => ?_⟩
    rw [map_add,map_add]
    exact (norm_add_le ..).trans (add_le_add (h σ t ht) (h' σ t ht))
  | monomial n x =>
    have hx : IsAlgebraic ℚ (x:ℂ) := mem_algebraicClosure_iff.mp x.property
    obtain ⟨C,hC⟩ := ((finite_conjugates hx).image norm).bddAbove
    refine ⟨max C 0,le_max_right ..,fun σ t ht => ?_⟩
    rw [aeval_monomial,map_mul,map_pow,norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)).trans
      ((hC ⟨_,⟨σ,rfl⟩,rfl⟩).trans (le_max_left ..))

private theorem bezout (P Q T : Polynomial Coeff) (h : IsCoprime Q T) :
    ∃ U V : Polynomial Coeff, P = U*T+V*Q := by
  obtain ⟨A,B,h⟩ := h
  exact ⟨P*B,P*A,by rw [mul_assoc,mul_assoc,←mul_add,add_comm,h,mul_one]⟩

theorem rational_reverse_decomposition (P Q T : Polynomial Coeff) (h : IsCoprime Q T)
    (hd : P.natDegree ≤ max Q.natDegree T.natDegree) :
    ∃ U V : Polynomial Coeff, ∀ t : ℂ, t ≠ 0 →
      aeval t P = aeval t⁻¹ U * aeval t T + aeval t⁻¹ V * aeval t Q := by
  let m := max Q.natDegree T.natDegree
  obtain ⟨U,V,he⟩ := bezout (reflect m P) _ _ (IncidenceCount.RationalPlaces.coprime_reflect Q T h)
  refine ⟨U,V,fun t ht => ?_⟩
  letI := invertibleOfNonzero ht
  have h' (F : Polynomial Coeff) (hF : F.natDegree ≤ m) :
      aeval t⁻¹ (reflect m F) * t^m = aeval t F := eval₂_reflect_mul_pow (algebraMap Coeff ℂ) t m F hF
  rw [←h' P hd,←h' Q (le_max_left ..),←h' T (le_max_right ..),he,map_add,map_mul,map_mul]
  ring

private theorem bound_disk (P : Polynomial Coeff) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 1 ≤ C ∧
      (∀ (S : ValuationSubring ℂ) (t : ℂ), t ∈ S → (D:ℂ)*aeval t P ∈ S) ∧
      (∀ (σ : ℂ ≃+* ℂ) t, ‖σ t‖ ≤ 1 → ‖σ (aeval t P)‖ ≤ C) := by
  obtain ⟨D,hD,h⟩ := disk_integral P
  obtain ⟨C,_,h'⟩ := disk_arch P
  refine ⟨D,max C 1,hD,le_max_right ..,?_,fun σ t ht => (h' σ t ht).trans (le_max_left ..)⟩
  intro S t ht
  have : IsIntegrallyClosedIn S.toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn S ℂ)
  exact h S.toSubring (fun _ hy => ModularValuation.mem_of_integral S.toSubring hy) t ht

private theorem linear_bounds (U V : Polynomial Coeff) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 1 ≤ C ∧
      (∀ (S : ValuationSubring ℂ) (t y m : ℂ), t ∈ S → m ∈ S → m*y ∈ S →
        m*((D:ℂ)*(aeval t U + aeval t V*y)) ∈ S) ∧
      (∀ (σ : ℂ ≃+* ℂ) t y, ‖σ t‖ ≤ 1 →
        max ‖σ (aeval t U + aeval t V*y)‖ 1 ≤ C * max ‖σ y‖ 1) := by
  obtain ⟨a,A,ha,hA,h₁,h₂⟩ := bound_disk U
  obtain ⟨b,B,hb,hB,h₃,h₄⟩ := bound_disk V
  refine ⟨a*b,A+B,mul_pos ha hb,by linarith,?_,?_⟩
  · intro S t y m ht hm hy
    let R := S.toSubring
    rw [Nat.cast_mul]
    convert R.add_mem (R.mul_mem (R.mul_mem hm (natCast_mem R b)) (h₁ S t ht))
      (R.mul_mem (R.mul_mem hy (natCast_mem R a)) (h₃ S t ht)) using 1; ring
  intro σ t y ht
  have hu : ‖σ (aeval t U)‖ ≤ A*max ‖σ y‖ 1 :=
    (h₂ σ t ht).trans (le_mul_of_one_le_right (by positivity) (le_max_right ..))
  refine max_le ?_ (one_le_mul_of_one_le_of_one_le (by linarith) (le_max_right ..))
  rw [map_add,map_mul,add_mul]
  refine (norm_add_le ..).trans (add_le_add hu ?_)
  rw [norm_mul]
  exact mul_le_mul (h₄ σ t ht) (le_max_left ..) (norm_nonneg _) (by positivity)

theorem rational_ratio_bounds (P Q T : Polynomial Coeff) (hc : IsCoprime Q T)
    (hd : P.natDegree ≤ max Q.natDegree T.natDegree) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 1 ≤ C ∧ ∀ t : ℂ, aeval t T ≠ 0 →
      let x := aeval t P / aeval t T
      let y := aeval t Q / aeval t T
      (∀ (S : ValuationSubring ℂ) (m : ℂ), m ∈ S → m*y ∈ S → m*((D:ℂ)*x) ∈ S) ∧
      (∀ σ : ℂ ≃+* ℂ, max ‖σ x‖ 1 ≤ C * max ‖σ y‖ 1) := by
  obtain ⟨U,V,h⟩ := bezout P Q T hc
  obtain ⟨U',V',h'⟩ := rational_reverse_decomposition P Q T hc hd
  obtain ⟨a,A,ha,hA,h₁,h₂⟩ := linear_bounds U V
  obtain ⟨b,B,hb,hB,h₃,h₄⟩ := linear_bounds U' V'
  refine ⟨a*b,max A B,mul_pos ha hb,hA.trans (le_max_left ..),fun t ht => ?_⟩
  let x := aeval t P / aeval t T
  let y := aeval t Q / aeval t T
  have hu : x = aeval t U + aeval t V*y := by
    unfold x y
    rw [h,map_add,map_mul,map_mul,add_div,mul_div_cancel_right₀ _ ht,mul_div_assoc]
  have hv (hn : t ≠ 0) : x = aeval t⁻¹ U' + aeval t⁻¹ V'*y := by
    unfold x y
    rw [h' t hn,add_div,mul_div_cancel_right₀ _ ht,mul_div_assoc]
  refine ⟨fun S m hm hy => ?_,fun σ => ?_⟩
  · change m*((↑(a*b):ℂ)*x) ∈ S
    rw [Nat.cast_mul]
    by_cases h : t ∈ S
    · rw [hu]
      convert S.toSubring.mul_mem (natCast_mem S.toSubring b) (h₁ S t y m h hm hy) using 1;ring
    rw [hv (fun hh => h (hh.symm ▸ S.zero_mem))]
    have hi := S.nonunits_subset (S.inv_mem_nonunits_iff.mpr (.inr h))
    convert S.toSubring.mul_mem (natCast_mem S.toSubring a) (h₃ S t⁻¹ y m hi hm hy) using 1;ring
  change max ‖σ x‖ 1 ≤ _*max ‖σ y‖ 1
  by_cases h : ‖σ t‖ ≤ 1
  · rw [hu];exact (h₂ σ t y h).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  rw [hv (by rintro rfl;simp at h)]
  have hi : ‖σ t⁻¹‖ ≤ 1 := by rw [map_inv₀,norm_inv];exact inv_le_one_of_one_le₀ (le_of_not_ge h)
  exact (h₄ σ t⁻¹ y hi).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

theorem rational_weights (P R Q T : Polynomial Coeff) (hc : IsCoprime Q T)
    (hd : max P.natDegree R.natDegree ≤ max Q.natDegree T.natDegree) (c : Coeff) :
    ∃ (D : ℕ) (A : ℝ), 0 < D ∧ 1 ≤ A ∧ ∀ u : ℂ, aeval u R ≠ 0 → aeval u T ≠ 0 →
      Weights D A (aeval u P/aeval u R) (aeval u Q/aeval u T) ((c:ℂ)*aeval u R/aeval u T) := by
  have hh (F : Polynomial Coeff) (hF : F.natDegree ≤ max P.natDegree R.natDegree) :
      (C c*F).natDegree ≤ max Q.natDegree T.natDegree :=
    (natDegree_mul_le.trans (by simpa using hF)).trans hd
  obtain ⟨d,A,hd',hA,h₁⟩ := rational_ratio_bounds (C c*R) Q T hc (hh _ (le_max_right ..))
  obtain ⟨e,B,he,hB,h₂⟩ := rational_ratio_bounds (C c*P) Q T hc (hh _ (le_max_left ..))
  refine ⟨d*e,max A B,mul_pos hd' he,hA.trans (le_max_left ..),fun u hr ht => ?_⟩
  let x := aeval u P/aeval u R
  let y := aeval u Q/aeval u T
  let r := (c:ℂ)*aeval u R/aeval u T
  have hr₁ : aeval u (C c*R)/aeval u T = r := by rw [map_mul,aeval_C];rfl
  have hr₂ : aeval u (C c*P)/aeval u T = r*x := by
    rw [map_mul,aeval_C]
    change (c:ℂ)*aeval u P/aeval u T = _
    unfold r x;field_simp
  have ha := h₁ u ht
  have hb := h₂ u ht
  rw [hr₁] at ha
  rw [hr₂] at hb
  change Weights _ _ x y r
  constructor
  · intro S v hv hy
    rw [Nat.cast_mul,show v*((↑d*↑e:ℂ)*r)=v*(d*r)*e by ring]
    refine ⟨S.toSubring.mul_mem (ha.1 S v hv hy) (natCast_mem S.toSubring e),?_⟩
    rw [show v*(d*r)*e*x=v*(e*(r*x))*d by ring]
    exact S.toSubring.mul_mem (hb.1 S v hv hy) (natCast_mem S.toSubring d)
  intro σ
  rw [mul_max_of_nonneg _ _ (norm_nonneg _),mul_one,←norm_mul,←map_mul]
  exact max_le ((le_max_left ..).trans ((hb.2 σ).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))))
    ((le_max_left ..).trans ((ha.2 σ).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))))

end
end ZilberPink.Legendre.CM.Node.HeckeTarget

/-! # A pair of rational invariant functions in shifted coordinates -/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget
open Polynomial
noncomputable section

structure RationalChart where
  P : Polynomial Coeff
  R : Polynomial Coeff
  Q : Polynomial Coeff
  T : Polynomial Coeff

namespace RationalChart

variable (f : RationalChart)

def X (s : ℂ) : ℂ := aeval s f.P / aeval s f.R
def Y (s : ℂ) : ℂ := aeval s f.Q / aeval s f.T
def weight (s : ℂ) : ℂ := aeval s f.R / aeval s f.T

def Good (s : ℂ) : Prop := aeval s f.R ≠ 0 ∧ aeval s f.T ≠ 0

def Valid : Prop :=
  IsCoprime f.P f.R ∧ IsCoprime f.Q f.T ∧ f.R ≠ 0 ∧ f.T ≠ 0 ∧
    max f.P.natDegree f.R.natDegree = max f.Q.natDegree f.T.natDegree ∧
    0 < max f.P.natDegree f.R.natDegree

def Free : Prop :=
  ∀ N : ℕ, 0 < N → ∃ t, f.Good t ∧ ¬Correspondence N (f.X t+768) (f.Y t+768)

end RationalChart
end
end ZilberPink.Legendre.CM.Node.HeckeTarget

/-!
# Fields and discriminant bounds for a pair of rational functions

Adjoining coefficients and a fixed rescaling constant costs a
bounded factor in the degree of the parameter field.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart
open Polynomial
noncomputable section

private theorem eval_field (P : Polynomial Coeff) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F),
      ∀ (E : IntermediateField ℚ ℂ), F ≤ E → ∀ s ∈ E, aeval s P ∈ E := by
  induction P using Polynomial.induction_on' with
  | add P Q ih ih' =>
    obtain ⟨F,hF,h⟩ := ih
    obtain ⟨G,hG,h'⟩ := ih'
    letI := hF
    letI := hG
    refine ⟨F ⊔ G,NumberField.of_module_finite ℚ _,fun E he s hs => ?_⟩
    rw [map_add]
    exact E.add_mem (h E (le_sup_left.trans he) s hs) (h' E (le_sup_right.trans he) s hs)
  | monomial n a =>
    let F := IntermediateField.adjoin ℚ {(a:ℂ)}
    have : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional
      (mem_algebraicClosure_iff.mp a.property).isIntegral
    refine ⟨F,NumberField.of_module_finite ℚ _,fun E he s hs => ?_⟩
    rw [aeval_monomial]
    exact E.mul_mem (he (IntermediateField.mem_adjoin_simple_self ℚ _)) (E.pow_mem hs n)

theorem value_field (f : RationalChart) (c : Coeff) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F),
      ∀ (E : IntermediateField ℚ ℂ), F ≤ E → ∀ s ∈ E,
        f.X s ∈ E ∧ f.Y s ∈ E ∧ (c:ℂ)*f.weight s ∈ E := by
  obtain ⟨P,hP,h₁⟩ := eval_field f.P
  letI := hP
  obtain ⟨Q,hQ,h₂⟩ := eval_field f.Q
  letI := hQ
  obtain ⟨R,hR,h₃⟩ := eval_field f.R
  letI := hR
  obtain ⟨T,hT,h₄⟩ := eval_field f.T
  letI := hT
  obtain ⟨S,hS,h₅⟩ := eval_field (C c)
  letI := hS
  let F := ((P ⊔ Q) ⊔ (R ⊔ T)) ⊔ S
  refine ⟨F,NumberField.of_module_finite ℚ _,fun E he s hs => ?_⟩
  obtain ⟨⟨⟨hp,hq⟩,⟨hr,ht⟩⟩,hc⟩ := (show ((P ≤ E ∧ Q ≤ E) ∧ (R ≤ E ∧ T ≤ E)) ∧ S ≤ E by
    simpa only [F,sup_le_iff] using he)
  have hc' := h₅ E hc s hs
  rw [aeval_C] at hc'
  exact ⟨E.div_mem (h₁ E hp s hs) (h₃ E hr s hs),E.div_mem (h₂ E hq s hs) (h₄ E ht s hs),
    E.mul_mem hc' (E.div_mem (h₃ E hr s hs) (h₄ E ht s hs))⟩

/-- Only the two invariants and the scaled denominator ratio are
needed. A fixed auxiliary field may contain the scaling constant or
the coefficients of the chart. -/
theorem parameter_values (f : RationalChart) (hv : f.Valid) (c : Coeff) (L : ℝ)
    (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (s : ℂ),
      f.X s ∈ F ⊔ K → f.Y s ∈ F ⊔ K → (c:ℂ)*f.weight s ∈ F ⊔ K →
      ∀ {M : MatZ} {N : ℕ} {z : ℂ}, f.Good s → 0 < N → M.det = N → 0 < z.im →
        f.X s+768 ∉ Andre.singular → f.X s = Delta.J z → f.Y s = Delta.J (frac M z) →
        ∃ k : ℕ, (k:ℝ) ≤ C*(Module.finrank ℚ K:ℝ)*(1+Real.log N) ∧
          RatioLog.Bounded ((N:ℂ)^12*slash M z*((c:ℂ)*f.weight s)) k k ∧ L*N ≤ (2:ℝ)^k := by
  obtain ⟨D,A,hD,_,hw⟩ := rational_weights f.P f.R f.Q f.T hv.2.1 hv.2.2.2.2.1.le c
  obtain ⟨C,hC,h⟩ := weighted_parameter hD A L
  refine ⟨C*Module.finrank ℚ F,one_le_mul_of_one_le_of_one_le hC
    (Nat.one_le_cast.mpr Module.finrank_pos),?_⟩
  intro K _ s hi hj hk M N z hs hN hM hz ho hx hy
  let E := F ⊔ K
  have : NumberField E := NumberField.of_module_finite ℚ E
  have hp : Weights D A (f.X s) (f.Y s) ((c:ℂ)*f.weight s) := by
    rw [weight,←mul_div_assoc]
    exact hw s hs.1 hs.2
  rw [hx,hy] at hp
  obtain ⟨k,hk,hb,hl⟩ := h E hN hM hz (by rwa [Andre.j,←hx]) (hx ▸ hi) (hy ▸ hj) hk hp
  refine ⟨k,hk.trans ?_,hb,hl⟩
  have hpos := Real.log_nonneg (Nat.one_le_cast.mpr hN : (1:ℝ) ≤ N)
  rw [mul_assoc C (Module.finrank ℚ F:ℝ),←Nat.cast_mul]
  gcongr
  exact IntermediateField.finrank_sup_le F K

theorem parameter (f : RationalChart) (hv : f.Valid) (c : Coeff) (L : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (s : K)
      {M : MatZ} {N : ℕ} {z : ℂ}, f.Good s → 0 < N → M.det = N → 0 < z.im →
      f.X s+768 ∉ Andre.singular → f.X s = Delta.J z → f.Y s = Delta.J (frac M z) →
      ∃ k : ℕ, (k:ℝ) ≤ C*(Module.finrank ℚ K:ℝ)*(1+Real.log N) ∧
        RatioLog.Bounded ((N:ℂ)^12*slash M z*((c:ℂ)*f.weight s)) k k ∧ L*N ≤ (2:ℝ)^k := by
  obtain ⟨F,hF,hval⟩ := f.value_field c
  letI := hF
  obtain ⟨C,hC,h⟩ := f.parameter_values hv c L F
  refine ⟨C,hC,fun K _ s => ?_⟩
  obtain ⟨hi,hj,hk⟩ := hval (F ⊔ K) le_sup_left s ((show K ≤ F ⊔ K from le_sup_right) s.property)
  exact h K s hi hj hk

end
end ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart
