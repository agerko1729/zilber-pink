import ZilberPink.CommonPole.HeckeHeight
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Height under a fixed rational function

`IncidenceCount.rational_height` is the affine form of the classical
height estimate on the projective line. See J. H. Silverman,
*The Arithmetic of Dynamical Systems*, Theorem 3.11.

For coprime polynomials $P,Q$ with algebraic coefficients put
$d=\max(\deg P,\deg Q)$. The absolute logarithmic height of
$P(t)/Q(t)$ differs from $d h(t)$ by a bounded amount outside
the poles. The bound is independent of the field of the point.

The two local coordinates are $t$ and $1/t$. In each, a Bézout
identity bounds the size of the pair from below on the unit disk.
A single integer clears the coefficients in both identities.
The global upper and lower estimates use the product formula.
-/

namespace ZilberPink.IncidenceCount.RationalPlaces

open Polynomial NumberField
noncomputable section

variable {F K : Type} [Field F] [Field K]

private theorem reflect_eval (j : F →+* K) {t : K} (ht : t ≠ 0) {P : Polynomial F}
    {d : ℕ} (h : P.natDegree ≤ d) :
    (reflect d P).eval₂ j t⁻¹ * t^d = P.eval₂ j t := by
  letI := invertibleOfNonzero ht
  simpa only [invOf_eq_inv] using eval₂_reflect_mul_pow j t d P h

theorem coprime_reflect {F : IntermediateField ℚ ℂ} (P Q : Polynomial F)
    (hc : IsCoprime P Q) :
    let d := max P.natDegree Q.natDegree
    IsCoprime (reflect d P) (reflect d Q) := by
  intro d
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed F ℂ] at hc ⊢
  intro z
  by_cases hz : z = 0
  · subst z
    have h (p : Polynomial F) : aeval (0:ℂ) (reflect d p) = (p.coeff d : ℂ) := by
      simp [aeval_def,coeff_reflect,revAt_le]
    rw [h,h]
    by_cases hd : d = 0
    · simpa [aeval_def,hd] using hc 0
    have hn (p : Polynomial F) (hp : d = p.natDegree) : (p.coeff d : ℂ) ≠ 0 := by
      have hr : p ≠ 0 := fun he => hd (hp.trans (by rw [he,natDegree_zero]))
      rw [hp,coeff_natDegree]
      exact (map_ne_zero (algebraMap F ℂ)).mpr (leadingCoeff_ne_zero.mpr hr)
    rcases le_total P.natDegree Q.natDegree with h | h
    · exact Or.inr (hn Q (max_eq_right h))
    exact Or.inl (hn P (max_eq_left h))
  have h (p : Polynomial F) (hp : p.natDegree ≤ d) (hn : aeval z⁻¹ p ≠ 0) :
      aeval z (reflect d p) ≠ 0 := by
    have he := reflect_eval (algebraMap F ℂ) (inv_ne_zero hz) hp
    rw [inv_inv,←aeval_def,←aeval_def] at he
    exact left_ne_zero_of_mul (he.trans_ne hn)
  exact (hc z⁻¹).imp (h P (le_max_left _ _)) (h Q (le_max_right _ _))

variable (j : F →+* K) (v : AbsoluteValue K ℝ) (m : K) (L G : ℝ)

/-- Bounds on the disk follow by applying a Bézout identity there. -/
private theorem unit_bounds (P Q A B : Polynomial F) (h : A*P+B*Q = 1)
    (hl : 1 ≤ L) (hg : 0 ≤ G) (hv : ∀ a b, v (a+b) ≤ L*max (v a) (v b))
    (t : K) (hp : v (m*P.eval₂ j t) ≤ G) (hq : v (m*Q.eval₂ j t) ≤ G)
    (ha : v (m*A.eval₂ j t) ≤ G) (hb : v (m*B.eval₂ j t) ≤ G) :
    let R := max (v (P.eval₂ j t)) (v (Q.eval₂ j t))
    v m * R ≤ L*G ∧ v m ≤ L*G*R := by
  intro R
  constructor
  · rw [show R = _ from rfl,mul_max_of_nonneg _ _ (v.nonneg m),←map_mul,←map_mul]
    exact (max_le hp hq).trans (le_mul_of_one_le_left hg hl)
  have he := congrArg (eval₂ j t) h
  simp only [eval₂_add,eval₂_mul,eval₂_one] at he
  have hm : m = m*A.eval₂ j t*P.eval₂ j t + m*B.eval₂ j t*Q.eval₂ j t := by
    linear_combination -m * he
  rw [hm,mul_assoc L]
  refine (hv _ _).trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by linarith))
  · rw [map_mul]
    exact mul_le_mul ha (le_max_left ..) (v.nonneg _) hg
  rw [map_mul]
  exact mul_le_mul hb (le_max_right ..) (v.nonneg _) hg

theorem pair_bounds (P Q A B E H : Polynomial F) (d : ℕ)
    (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    (h₁ : A*P+B*Q = 1) (h₂ : E*reflect d P+H*reflect d Q = 1)
    (hl : 1 ≤ L) (hg : 0 ≤ G) (hv : ∀ a b, v (a+b) ≤ L*max (v a) (v b))
    (hh : ∀ f ∈ [P,Q,A,B,reflect d P,reflect d Q,E,H],
      ∀ x : K, v x ≤ 1 → v (m*f.eval₂ j x) ≤ G) (t : K) :
    let R := max (v (P.eval₂ j t)) (v (Q.eval₂ j t))
    let Z := max (v (t^d)) 1
    v m * R ≤ L*G*Z ∧ v m*Z ≤ L*G*R := by
  intro R Z
  rcases le_total (v t) 1 with ht | ht
  · have hz : Z = 1 := by unfold Z; rw [map_pow,max_eq_right (pow_le_one₀ (v.nonneg t) ht)]
    rw [hz,mul_one,mul_one]
    exact unit_bounds j v m L G P Q A B h₁ hl hg hv t
      (hh P (by simp) t ht) (hh Q (by simp) t ht) (hh A (by simp) t ht) (hh B (by simp) t ht)
  have hz : Z = v (t^d) := by unfold Z; rw [map_pow,max_eq_left (one_le_pow₀ ht)]
  have hn : t ≠ 0 := by intro he;rw [he,map_zero] at ht; linarith
  have hi : v t⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ ht
  obtain ⟨hu,hw⟩ := unit_bounds j v m L G (reflect d P) (reflect d Q) E H h₂ hl hg hv t⁻¹
    (hh _ (by simp) _ hi) (hh _ (by simp) _ hi) (hh _ (by simp) _ hi) (hh _ (by simp) _ hi)
  have he : R = max (v ((reflect d P).eval₂ j t⁻¹)) (v ((reflect d Q).eval₂ j t⁻¹)) * Z := by
    rw [hz,max_mul_of_nonneg _ _ (v.nonneg _),←map_mul,←map_mul,
      reflect_eval _ hn hp,reflect_eval _ hn hq]
  have hZ : 0 ≤ Z := hz.symm ▸ v.nonneg _
  rw [he,←mul_assoc,←mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right hu hZ,mul_le_mul_of_nonneg_right hw hZ⟩

theorem ratio_bounds (p q x : K) (hq : q ≠ 0)
    (h : v m * max (v p) (v q) ≤ G * max (v x) 1 ∧
      v m * max (v x) 1 ≤ G * max (v p) (v q)) :
    v (m*q) * max (v (p/q)) 1 ≤ G * max (v x) 1 ∧
      v (m/q) * max (v x) 1 ≤ G * max (v (p/q)) 1 := by
  have hu : 0 < v q := v.pos hq
  have he : max (v p) (v q) = v q * max (v (p/q)) 1 := by
    rw [mul_max_of_nonneg _ _ hu.le,mul_one,←map_mul,mul_div_cancel₀ _ hq]
  rw [he] at h
  constructor
  · rw [map_mul,mul_assoc]
    exact h.1
  rw [map_div₀,div_mul_eq_mul_div,div_le_iff₀ hu]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using h.2

end
end ZilberPink.IncidenceCount.RationalPlaces

namespace ZilberPink.IncidenceCount.RationalPlaces

open Polynomial NumberField
noncomputable section

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem integral_nat (m : ℕ) : IsIntegral ℤ (m:F) := by
  simpa using isIntegral_algebraMap (A:=F) (x:=(m:ℤ))

private theorem clear_coeffs (s : Finset F) :
    ∃ m : ℕ, 0 < m ∧ ∀ a ∈ s, IsIntegral ℤ ((m:F)*a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | insert a s _ ih =>
    obtain ⟨m,hm,_,hi⟩ := ProjectiveHeight.exists_denominator a
    obtain ⟨n,hn,h⟩ := ih
    refine ⟨m*n,mul_pos hm hn,fun b hb => ?_⟩
    rw [Nat.cast_mul]
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rw [mul_right_comm]
      exact hi.mul (integral_nat n)
    rw [mul_assoc]
    exact (integral_nat m).mul (h b hb)

theorem clear_list (S : List (Polynomial F)) :
    ∃ m : ℕ, 0 < m ∧ ∀ p ∈ S, ∀ i, IsIntegral ℤ ((m:F)*p.coeff i) := by
  classical
  let s := S.toFinset.biUnion (fun p => p.support.image p.coeff)
  obtain ⟨m,hm,h⟩ := clear_coeffs s
  refine ⟨m,hm,fun p hp i => ?_⟩
  by_cases hi : p.coeff i = 0
  · rw [hi,mul_zero]
    exact isIntegral_zero
  apply h
  exact Finset.mem_biUnion.mpr ⟨p,List.mem_toFinset.mpr hp,
    Finset.mem_image.mpr ⟨i,mem_support_iff.mpr hi,rfl⟩⟩

variable {K : Type} [Field K] [NumberField K]

omit [NumberField F] in
theorem unit_finite (j : F →+* K) (m : ℕ) (p : Polynomial F)
    (h : ∀ i, IsIntegral ℤ ((m:F)*p.coeff i)) (v : FinitePlace K)
    (x : K) (hx : v x ≤ 1) : v ((m:K)*p.eval₂ j x) ≤ 1 := by
  have hm (i : ℕ) : v ((m:K)*j (p.coeff i)) ≤ 1 := by
    have hi : IsIntegral ℤ (j ((m:F)*p.coeff i)) := (h i).map j.toIntAlgHom
    rw [map_mul,map_natCast] at hi
    rw [← v.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal ⟨_,hi⟩
  rw [eval₂_eq_sum_range,Finset.mul_sum]
  have he (n : ℕ) : v (∑ i ∈ Finset.range n, (m:K)*(j (p.coeff i)*x^i)) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      refine (v.add_le _ _).trans (max_le ih ?_)
      rw [←mul_assoc,map_mul,map_pow]
      exact mul_le_one₀ (hm n) (by positivity) (pow_le_one₀ (apply_nonneg v x) hx)
  exact he _

theorem unit_infinite (S : List (Polynomial F)) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K] (j : F →+* K) (σ : K →+* ℂ),
      ∀ p ∈ S, ∀ x : K, ‖σ x‖ ≤ 1 → ‖σ ((m:K)*p.eval₂ j x)‖ ≤ C := by
  classical
  let H := fun p : Polynomial F =>
    ∑ i ∈ Finset.range (p.natDegree+1), Height.mulHeight₁ ((m:F)*p.coeff i)
  obtain ⟨D,hD⟩ := (S.toFinset.finite_toSet.image H).bddAbove
  refine ⟨max 1 D,le_max_left ..,?_⟩
  intro K _ _ j σ p hp x hx
  have h : H p ≤ D := hD ⟨p,List.mem_toFinset.mpr hp,rfl⟩
  refine le_trans ?_ (h.trans (le_max_right ..))
  rw [eval₂_eq_sum_range,Finset.mul_sum,map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [←mul_assoc,←map_natCast j m,←map_mul j,map_mul σ,norm_mul,map_pow,norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans
    (HeightBox.norm_embedding_le_mulHeight₁ (σ.comp j) _)

end
end ZilberPink.IncidenceCount.RationalPlaces

namespace ZilberPink.IncidenceCount.RationalPlaces

open Polynomial NumberField Precision.LineApprox
open Legendre.CM.Node.HeckeTarget
noncomputable section

/-- The comparison is uniform under all embeddings of a fixed
coefficient field into any number field. -/
theorem height_eval₂ {F : IntermediateField ℚ ℂ} [NumberField F]
    (P Q : Polynomial F) (hc : IsCoprime P Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K] (j : F →+* K) (t : K),
      Q.eval₂ j t ≠ 0 → |absoluteHeight (P.eval₂ j t / Q.eval₂ j t) -
        (max P.natDegree Q.natDegree : ℕ)*absoluteHeight t| ≤ C := by
  let d := max P.natDegree Q.natDegree
  obtain ⟨E,H,h₂⟩ := coprime_reflect P Q hc
  obtain ⟨A,B,h₁⟩ := hc
  let S := [P,Q,A,B,reflect d P,reflect d Q,E,H]
  obtain ⟨m,hm,h⟩ := clear_list S
  obtain ⟨D,hD,hi⟩ := unit_infinite S m
  have hG : 1 ≤ 2*D := by linarith
  refine ⟨Real.log (2*D),Real.log_nonneg hG,?_⟩
  intro K _ _ j t hq
  let p := P.eval₂ j t
  let q := Q.eval₂ j t
  let x := t^d
  let y := p/q
  let a := (m:K)*q
  let b := (m:K)/q
  have hp : (m:K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hb (v : AbsoluteValue K ℝ) (L G : ℝ) (hl : 1 ≤ L) (hg : 0 ≤ G)
      (hv : ∀ u w, v (u+w) ≤ L*max (v u) (v w))
      (hh : ∀ f ∈ S, ∀ z, v z ≤ 1 → v ((m:K)*f.eval₂ j z) ≤ G) :
      v a * max (v y) 1 ≤ L*G*max (v x) 1 ∧
      v b * max (v x) 1 ≤ L*G*max (v y) 1 :=
    ratio_bounds v (m:K) (L*G) p q x hq (pair_bounds j v (m:K) L G
      P Q A B E H d (le_max_left ..) (le_max_right ..) h₁ h₂ hl hg hv hh t)
  have hf (v : FinitePlace K) :
      v a * max (v y) 1 ≤ max (v x) 1 ∧ v b * max (v x) 1 ≤ max (v y) 1 := by
    have he := hb v.val 1 1 le_rfl zero_le_one (by
      intro u w
      rw [one_mul]
      exact v.add_le u w) (fun f hf z hz => unit_finite j m f (h f hf) v z hz)
    simp only [one_mul] at he
    exact he
  have ha (σ : K →+* ℂ) :
      ‖σ a‖ * max ‖σ y‖ 1 ≤ 2*D*max ‖σ x‖ 1 ∧
      ‖σ b‖ * max ‖σ x‖ 1 ≤ 2*D*max ‖σ y‖ 1 := by
    let v := (InfinitePlace.mk σ).val
    have hv (u w : K) : v (u+w) ≤ 2*max (v u) (v w) := by
      linarith only [v.add_le u w,le_max_left (v u) (v w),le_max_right (v u) (v w)]
    exact hb v 2 D (by norm_num) (by positivity) hv (hi K j σ)
  have hu := height_of_local_ratio x y a (mul_ne_zero hp hq) (2*D) hG
    (fun σ => (ha σ).1) (fun v => (hf v).1)
  have hv := height_of_local_ratio y x b (div_ne_zero hp hq) (2*D) hG
    (fun σ => (ha σ).2) (fun v => (hf v).2)
  have he : absoluteHeight x = d*absoluteHeight t := by
    unfold x absoluteHeight
    rw [Height.logHeight₁_pow,mul_div_assoc]
  change |absoluteHeight y - (d:ℝ)*absoluteHeight t| ≤ _
  rw [← he]
  exact abs_le.mpr ⟨by linarith only [hv], by linarith only [hu]⟩

end
end ZilberPink.IncidenceCount.RationalPlaces

namespace ZilberPink.IncidenceCount

open Polynomial Precision.LineApprox
noncomputable section

private theorem lift_polynomials (P Q : Polynomial ℂ)
    (hP : ∀ i, IsAlgebraic ℚ (P.coeff i)) (hQ : ∀ i, IsAlgebraic ℚ (Q.coeff i)) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (p q : Polynomial F),
      p.map (algebraMap F ℂ) = P ∧ q.map (algebraMap F ℂ) = Q := by
  classical
  let S := P.support.image P.coeff ∪ Q.support.image Q.coeff
  have hS : ∀ a ∈ S, IsAlgebraic ℚ a := by
    intro a ha
    simp only [S,Finset.mem_union,Finset.mem_image] at ha
    rcases ha with ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩
    · exact hP i
    exact hQ i
  let F := IntermediateField.adjoin ℚ (S : Set ℂ)
  have : FiniteDimensional ℚ F :=
    IntermediateField.finiteDimensional_adjoin (fun a ha => (hS a ha).isIntegral)
  have : NumberField F := NumberField.of_module_finite ℚ _
  have h (f : Polynomial ℂ) (hf : f.support.image f.coeff ⊆ S) :
      ∃ g : Polynomial F, g.map (algebraMap F ℂ) = f := by
    apply (mem_lifts f).mp
    apply (lifts_iff_coeff_lifts f).mpr
    intro i
    have hm : f.coeff i ∈ F := by
      by_cases hi : f.coeff i = 0
      · rw [hi];exact F.zero_mem
      exact IntermediateField.subset_adjoin ℚ _ (hf (Finset.mem_image.mpr ⟨i,mem_support_iff.mpr hi,rfl⟩))
    exact ⟨⟨_,hm⟩,rfl⟩
  obtain ⟨p,hp⟩ := h P Finset.subset_union_left
  obtain ⟨q,hq⟩ := h Q Finset.subset_union_right
  exact ⟨F,inferInstance,p,q,hp,hq⟩

/-- Functoriality of absolute logarithmic height for a fixed rational
function on the line. The parameter field need not contain its coefficients. -/
theorem rational_height (P Q : Polynomial ℂ)
    (hP : ∀ i, IsAlgebraic ℚ (P.coeff i)) (hQ : ∀ i, IsAlgebraic ℚ (Q.coeff i))
    (hc : IsCoprime P Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (t u : K),
      Q.eval (t:ℂ) ≠ 0 → (u:ℂ) = P.eval (t:ℂ) / Q.eval (t:ℂ) →
      |absoluteHeight u - (max P.natDegree Q.natDegree : ℕ)*absoluteHeight t| ≤ C := by
  obtain ⟨F,hF,p,q,hp,hq⟩ := lift_polynomials P Q hP hQ
  letI := hF
  have h : IsCoprime p q := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed F ℂ]
    intro z
    have hv := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ P Q).mp hc z
    rw [←eval_map_algebraMap,←eval_map_algebraMap,hp,hq]
    simpa using hv
  obtain ⟨C,hC,hh⟩ := RationalPlaces.height_eval₂ p q h
  refine ⟨C,hC,?_⟩
  intro K _ t u hn he
  let E := F ⊔ K
  have : NumberField E := NumberField.of_module_finite ℚ _
  let i := (IntermediateField.inclusion (show F ≤ E from le_sup_left)).toRingHom
  let j := (IntermediateField.inclusion (show K ≤ E from le_sup_right)).toRingHom
  have hv (f : Polynomial F) :
      algebraMap E ℂ (f.eval₂ i (j t)) = (f.map (algebraMap F ℂ)).eval (t:ℂ) := by
    rw [hom_eval₂,eval_map]
    rfl
  have hne : q.eval₂ i (j t) ≠ 0 := by
    intro hz
    apply hn
    rw [← hq,←hv,hz,map_zero]
  have he' : p.eval₂ i (j t) / q.eval₂ i (j t) = j u := by
    apply (algebraMap E ℂ).injective
    rw [map_div₀,hv,hv,hp,hq]
    exact he.symm
  have hu := hh E i (j t) hne
  rw [he',absoluteHeight_map,absoluteHeight_map] at hu
  rw [←hp,←hq,natDegree_map,natDegree_map]
  exact hu

end
end ZilberPink.IncidenceCount
