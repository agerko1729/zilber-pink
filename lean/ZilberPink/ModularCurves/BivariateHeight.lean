import ZilberPink.ModularCurves.RationalHeight
import Mathlib.Algebra.Polynomial.OfFn

/-!
# Heights of quotients of bivariate polynomials

For fixed algebraic polynomials $P,Q$ of bidegree at most $(m,n)$,
`IncidenceCount.bivariate_height` bounds the height of the quotient
at an algebraic pair $(x,y)$ by $m h(x)+n h(y)+O(1)$.
No coprimality or absence of base points is required. The theorem
applies only where $Q(x,y)$ is nonzero.

Bound the coefficients in $x$ by using the two charts in $y$.
Sum the terms in $x$, using a maximum at the finite places.
Clearing the resulting pair by a single fixed integer and applying
the product formula gives the two indicated height weights.

The last theorem, `IncidenceCount.bivariate_height_complex`, extends
the estimate to arbitrary complex coefficients at algebraic points
where the result is algebraic. Choose finitely many coordinates of the
denominator over the algebraic numbers. At each eligible point at least
one detects the denominator and preserves the equation for the quotient.
The separate degrees do not increase under these projections.
-/

namespace ZilberPink.IncidenceCount.BivariatePlaces

open NumberField Precision.LineApprox
noncomputable section

/-- A common multiplier cancels in the product over all places. -/
theorem height_of_local_ratio₂ {K : Type} [Field K] [NumberField K]
    (x y z s : K) (hs : s ≠ 0) (G : ℝ) (hG : 1 ≤ G)
    (hi : ∀ σ : K →+* ℂ, ‖σ s‖ * max ‖σ z‖ 1 ≤ G * (max ‖σ x‖ 1 * max ‖σ y‖ 1))
    (hf : ∀ v : FinitePlace K, v s * max (v z) 1 ≤ max (v x) 1 * max (v y) 1) :
    absoluteHeight z ≤ absoluteHeight x + absoluteHeight y + Real.log G := by
  have hi' (w : InfinitePlace K) : w s * max (w z) 1 ≤ G * (max (w x) 1 * max (w y) 1) := by
    rw [←w.norm_embedding_eq,←w.norm_embedding_eq,←w.norm_embedding_eq,←w.norm_embedding_eq]
    exact hi _
  have he : (∏ w : InfinitePlace K, (w s * max (w z) 1)^w.mult) *
      (∏ᶠ v : FinitePlace K, v s * max (v z) 1) = Height.mulHeight₁ z := by
    simp only [mul_pow,Finset.prod_mul_distrib]
    rw [finprod_mul_distrib (by fun_prop) (by fun_prop),mul_mul_mul_comm,
      NumberField.prod_abs_eq_one hs,one_mul,NumberField.mulHeight₁_eq]
  have hh : (∏ w : InfinitePlace K, (max (w x) 1 * max (w y) 1)^w.mult) *
      (∏ᶠ v : FinitePlace K, max (v x) 1 * max (v y) 1) =
        Height.mulHeight₁ x * Height.mulHeight₁ y := by
    simp only [mul_pow,Finset.prod_mul_distrib]
    rw [finprod_mul_distrib (by fun_prop) (by fun_prop),mul_mul_mul_comm,
      NumberField.mulHeight₁_eq,NumberField.mulHeight₁_eq]
  have hm : Height.mulHeight₁ z ≤ G ^ Module.finrank ℚ K * (Height.mulHeight₁ x * Height.mulHeight₁ y) := by
    rw [←he,←hh,←mul_assoc,←InfinitePlace.sum_mult_eq,
      ←Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib]
    refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ => by positivity)
      (Finset.prod_nonneg fun _ _ => by positivity)
    · apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro w _
      rw [←mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hi' w) _
    exact finprod_le_finprod (by fun_prop) (fun _ => by positivity) (by fun_prop) hf
  have d : (0:ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have h := Real.log_le_log (Height.mulHeight₁_pos z) hm
  have hx := (Height.mulHeight₁_pos x).ne'
  have hy := (Height.mulHeight₁_pos y).ne'
  rw [Real.log_mul (by positivity) (mul_ne_zero hx hy),Real.log_pow,Real.log_mul hx hy] at h
  simp only [←Height.logHeight₁_eq_log_mulHeight₁] at h
  unfold absoluteHeight
  rw [div_le_iff₀ d, add_mul, add_mul, div_mul_cancel₀ _ d.ne', div_mul_cancel₀ _ d.ne']
  linarith only [h]

end
end ZilberPink.IncidenceCount.BivariatePlaces

namespace ZilberPink.IncidenceCount.BivariatePlaces

open Polynomial NumberField
noncomputable section

variable {F K : Type} [Field F] [Field K] (j : F →+* K) (v : AbsoluteValue K ℝ)

/-- Outside the disk use the reflected polynomial at the reciprocal. -/
private theorem polynomial_bound (r : Polynomial F) (n : ℕ) (hr : r.natDegree ≤ n)
    (u : K) (L : ℝ) (h : ∀ f ∈ [r,reflect n r], ∀ t : K, v t ≤ 1 → v (u*f.eval₂ j t) ≤ L)
    (t : K) : v (u*r.eval₂ j t) ≤ L * max (v (t^n)) 1 := by
  rcases le_total (v t) 1 with ht | ht
  · rw [map_pow,max_eq_right (pow_le_one₀ (v.nonneg t) ht),mul_one]
    exact h r (by simp) t ht
  have hn : t ≠ 0 := by intro he;rw [he,map_zero] at ht; linarith
  have hi : v t⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ ht
  letI := invertibleOfNonzero hn
  have he : (reflect n r).eval₂ j t⁻¹ * t^n = r.eval₂ j t := by
    simpa only [invOf_eq_inv] using eval₂_reflect_mul_pow j t n r hr
  have hu : 1 ≤ v (t^n) := by rw [map_pow]; exact one_le_pow₀ ht
  rw [max_eq_left hu,←he,←mul_assoc,map_mul]
  exact mul_le_mul_of_nonneg_right (h _ (by simp) _ hi) (v.nonneg _)

def value (m : ℕ) (p : ℕ → Polynomial F) (x y : K) : K :=
  ∑ i ∈ Finset.range (m+1), (p i).eval₂ j y * x^i

def rows (m n : ℕ) (p : ℕ → Polynomial F) : List (Polynomial F) :=
  (List.range (m+1)).flatMap (fun i => [p i,reflect n (p i)])

theorem value_bound (m n : ℕ) (p : ℕ → Polynomial F)
    (hp : ∀ i ≤ m, (p i).natDegree ≤ n) (u : K) (L B : ℝ) (hL : 0 ≤ L)
    (hs : ∀ (f : ℕ → K) (D : ℝ), 0 ≤ D → (∀ i ≤ m, v (f i) ≤ D) →
      v (∑ i ∈ Finset.range (m+1), f i) ≤ B*D)
    (h : ∀ f ∈ rows m n p, ∀ t : K, v t ≤ 1 → v (u*f.eval₂ j t) ≤ L)
    (x y : K) :
    v (u*value j m p x y) ≤ (B*L) * (max (v (x^m)) 1 * max (v (y^n)) 1) := by
  rw [value,Finset.mul_sum,mul_assoc]
  apply hs _ _ (by positivity)
  intro i hi
  have he := polynomial_bound j v (p i) n (hp i hi) u L (fun f hf =>
    h f (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),hf⟩)) y
  have hz : v (x^i) ≤ max (v (x^m)) 1 := by
    rw [map_pow,map_pow]
    rcases le_total (v x) 1 with hx | hx
    · exact (pow_le_one₀ (v.nonneg x) hx).trans (le_max_right _ _)
    exact (pow_le_pow_right₀ hx hi).trans (le_max_left _ _)
  rw [←mul_assoc,map_mul]
  exact (mul_le_mul he hz (v.nonneg _) (by positivity)).trans_eq (by ring)

theorem finite_bound [NumberField K] (v' : FinitePlace K) (f : ℕ → K) (D : ℝ) (hD : 0 ≤ D)
    (m : ℕ) (h : ∀ i ≤ m, v' (f i) ≤ D) :
    v' (∑ i ∈ Finset.range (m+1), f i) ≤ 1*D := by
  rw [one_mul]
  have he (n : ℕ) (hn : n ≤ m+1) : v' (∑ i ∈ Finset.range n, f i) ≤ D := by
    induction n with
    | zero => simpa using hD
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact (v'.add_le _ _).trans (max_le (ih (by omega)) (h n (by omega)))
  exact he _ le_rfl

theorem infinite_bound (f : ℕ → K) (D : ℝ) (m : ℕ) (h : ∀ i ≤ m, v (f i) ≤ D) :
    v (∑ i ∈ Finset.range (m+1), f i) ≤ (m+1)*D := by
  refine (v.sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range (m+1), D :=
      Finset.sum_le_sum fun i hi => h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    _ = _ := by simp

end
end ZilberPink.IncidenceCount.BivariatePlaces

namespace ZilberPink.IncidenceCount.BivariatePlaces

open Polynomial NumberField Precision.LineApprox
noncomputable section

/-- A common denominator treats the two coefficient lists together. -/
theorem height_bound {F : Type} [Field F] [NumberField F] (p q : ℕ → Polynomial F)
    (m n : ℕ) (hp : ∀ i ≤ m, (p i).natDegree ≤ n) (hq : ∀ i ≤ m, (q i).natDegree ≤ n) :
    ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (j : F →+* K) (x y : K),
      value j m q x y ≠ 0 → absoluteHeight (value j m p x y / value j m q x y) ≤
        m*absoluteHeight x + n*absoluteHeight y + C := by
  let S := rows m n p ++ rows m n q
  obtain ⟨a,ha,h⟩ := RationalPlaces.clear_list S
  obtain ⟨D,hD,hi⟩ := RationalPlaces.unit_infinite S a
  let G := ((m:ℝ)+1)*D
  have hG : 1 ≤ G := one_le_mul_of_one_le_of_one_le (by simp) hD
  refine ⟨Real.log G,?_⟩
  intro K _ _ j x y hq'
  let t := value j m p x y
  let u := value j m q x y
  let s := (a:K)*u
  have hs : s ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr ha.ne') hq'
  have hb (v : AbsoluteValue K ℝ) (L B : ℝ) (hl : 0 ≤ L)
      (hv : ∀ (f : ℕ → K) (M : ℝ), 0 ≤ M → (∀ i ≤ m, v (f i) ≤ M) →
        v (∑ i ∈ Finset.range (m+1), f i) ≤ B*M)
      (hh : ∀ f ∈ S, ∀ w : K, v w ≤ 1 → v ((a:K)*f.eval₂ j w) ≤ L) :
      v s * max (v (t/u)) 1 ≤ (B*L)*(max (v (x^m)) 1 * max (v (y^n)) 1) := by
    have h₁ := value_bound j v m n p hp (a:K) L B hl hv
      (fun r hr => hh r (List.mem_append_left _ hr)) x y
    have h₂ := value_bound j v m n q hq (a:K) L B hl hv
      (fun r hr => hh r (List.mem_append_right _ hr)) x y
    rw [mul_max_of_nonneg _ _ (v.nonneg s),mul_one,←map_mul,
      show s*(t/u) = (a:K)*t by unfold s;rw [mul_assoc,mul_div_cancel₀ _ hq']]
    exact max_le h₁ h₂
  have hf (v : FinitePlace K) : v s * max (v (t/u)) 1 ≤ max (v (x^m)) 1 * max (v (y^n)) 1 := by
    have he := hb v.val 1 1 zero_le_one (fun f M hM hh => finite_bound v f M hM m hh)
      (fun f hf w hw => RationalPlaces.unit_finite j a f (h f hf) v w hw)
    simp only [one_mul] at he
    exact he
  have he (σ : K →+* ℂ) :
      ‖σ s‖ * max ‖σ (t/u)‖ 1 ≤ G*(max ‖σ (x^m)‖ 1 * max ‖σ (y^n)‖ 1) := by
    let v := (InfinitePlace.mk σ).val
    exact hb v D ((m:ℝ)+1) (by positivity)
      (fun f M _ hh => infinite_bound v f M m hh) (hi K j σ)
  have ht := height_of_local_ratio₂ (x^m) (y^n) (t/u) s hs G hG he hf
  have hpow (w : K) (k : ℕ) : absoluteHeight (w^k) = (k:ℝ)*absoluteHeight w := by
    unfold absoluteHeight
    rw [Height.logHeight₁_pow,mul_div_assoc]
  rw [hpow,hpow] at ht
  exact ht

end
end ZilberPink.IncidenceCount.BivariatePlaces

namespace ZilberPink.IncidenceCount

open Polynomial Precision.LineApprox BivariatePlaces
noncomputable section

private theorem lift_rows (P Q : Polynomial (Polynomial ℂ))
    (hP : ∀ i j, IsAlgebraic ℚ ((P.coeff i).coeff j))
    (hQ : ∀ i j, IsAlgebraic ℚ ((Q.coeff i).coeff j)) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (p q : ℕ → Polynomial F),
      (∀ i, (p i).map (algebraMap F ℂ) = P.coeff i) ∧
      (∀ i, (q i).map (algebraMap F ℂ) = Q.coeff i) := by
  classical
  let T := P.support.image P.coeff ∪ Q.support.image Q.coeff
  let S := T.biUnion (fun p => p.support.image p.coeff)
  have hS : ∀ a ∈ S, IsAlgebraic ℚ a := by
    intro a ha
    obtain ⟨r,hr,he⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
    simp only [T,Finset.mem_union,Finset.mem_image] at hr
    rcases hr with ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩
    · exact hP i j
    exact hQ i j
  let F := IntermediateField.adjoin ℚ (S : Set ℂ)
  have : FiniteDimensional ℚ F :=
    IntermediateField.finiteDimensional_adjoin (fun a ha => (hS a ha).isIntegral)
  have : NumberField F := NumberField.of_module_finite ℚ _
  have h (R : Polynomial (Polynomial ℂ)) (hr : R.support.image R.coeff ⊆ T) (i : ℕ) :
      ∃ g : Polynomial F, g.map (algebraMap F ℂ) = R.coeff i := by
    apply (mem_lifts _).mp
    apply (lifts_iff_coeff_lifts _).mpr
    intro j
    have hm : (R.coeff i).coeff j ∈ F := by
      by_cases hj : (R.coeff i).coeff j = 0
      · rw [hj]; exact F.zero_mem
      have hi : R.coeff i ≠ 0 := fun he => hj (by rw [he,coeff_zero])
      exact IntermediateField.subset_adjoin ℚ _ (Finset.mem_biUnion.mpr ⟨_,
        hr (Finset.mem_image.mpr ⟨i,mem_support_iff.mpr hi,rfl⟩),
        Finset.mem_image.mpr ⟨j,mem_support_iff.mpr hj,rfl⟩⟩)
    exact ⟨⟨_,hm⟩,rfl⟩
  choose p hp using h P Finset.subset_union_left
  choose q hq using h Q Finset.subset_union_right
  exact ⟨F,inferInstance,p,q,hp,hq⟩

/-- Separate degrees give separate height weights for a bivariate
quotient wherever it is defined. The point field may vary. -/
theorem bivariate_height (P Q : Polynomial (Polynomial ℂ))
    (hP : ∀ i j, IsAlgebraic ℚ ((P.coeff i).coeff j))
    (hQ : ∀ i j, IsAlgebraic ℚ ((Q.coeff i).coeff j))
    (m n : ℕ) (hp : P.natDegree ≤ m) (hq : Q.natDegree ≤ m)
    (hp' : ∀ i, (P.coeff i).natDegree ≤ n) (hq' : ∀ i, (Q.coeff i).natDegree ≤ n) :
    ∃ C : ℝ, ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y z : K),
      (Q.map (evalRingHom (y:ℂ))).eval (x:ℂ) ≠ 0 →
      (z:ℂ) = (P.map (evalRingHom (y:ℂ))).eval (x:ℂ) / (Q.map (evalRingHom (y:ℂ))).eval (x:ℂ) →
      absoluteHeight z ≤ m*absoluteHeight x + n*absoluteHeight y + C := by
  obtain ⟨F,hF,p,q,hu,hv⟩ := lift_rows P Q hP hQ
  letI := hF
  have ha (i : ℕ) : (p i).natDegree ≤ n := by simpa [←hu] using hp' i
  have hb (i : ℕ) : (q i).natDegree ≤ n := by simpa [←hv] using hq' i
  obtain ⟨C,hh⟩ := height_bound p q m n (fun i _ => ha i) (fun i _ => hb i)
  refine ⟨C,?_⟩
  intro K _ x y z hn he
  let E := F ⊔ K
  have : NumberField E := NumberField.of_module_finite ℚ _
  let i := (IntermediateField.inclusion (show F ≤ E from le_sup_left)).toRingHom
  let j := (IntermediateField.inclusion (show K ≤ E from le_sup_right)).toRingHom
  have hf (R : Polynomial (Polynomial ℂ)) (r : ℕ → Polynomial F)
      (hr : ∀ k, (r k).map (algebraMap F ℂ) = R.coeff k) (hd : R.natDegree ≤ m) :
      algebraMap E ℂ (BivariatePlaces.value i m r (j x) (j y)) = (R.map (evalRingHom (y:ℂ))).eval (x:ℂ) := by
    rw [BivariatePlaces.value,map_sum,eval_map,eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd)]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul,map_pow,hom_eval₂,←hr k]
    change (r k).eval₂ (algebraMap F ℂ) (y:ℂ) * (x:ℂ)^k =
      ((r k).map (algebraMap F ℂ)).eval (y:ℂ) * (x:ℂ)^k
    rw [eval_map]
  have hne : BivariatePlaces.value i m q (j x) (j y) ≠ 0 := by
    intro hz
    apply hn
    rw [←hf Q q hv hq,hz,map_zero]
  have he' : BivariatePlaces.value i m p (j x) (j y) / BivariatePlaces.value i m q (j x) (j y) = j z := by
    apply (algebraMap E ℂ).injective
    rw [map_div₀,hf P p hu hp,hf Q q hv hq]
    exact he.symm
  simpa only [he',absoluteHeight_map] using hh E i (j x) (j y) hne

end
end ZilberPink.IncidenceCount

namespace ZilberPink.IncidenceCount.BivariatePlaces

open Polynomial
noncomputable section

local notation "A" => algebraicClosure ℚ ℂ

private def applyCoeff {R : Type} [Semiring R] (f : R → R) (p : Polynomial R) :
    Polynomial R := by
  classical
  exact ofFn (p.natDegree+1) (fun i => f (p.coeff i))

private theorem degree_applyCoeff {R : Type} [Semiring R] (f : R → R) (p : Polynomial R) :
    (applyCoeff f p).natDegree ≤ p.natDegree := by
  classical
  exact Nat.lt_succ_iff.mp (ofFn_natDegree_lt (by omega) _)

private theorem coeff_applyCoeff {R : Type} [Semiring R] (f : R → R) (p : Polynomial R)
    (h : f 0 = 0) (i : ℕ) : (applyCoeff f p).coeff i = f (p.coeff i) := by
  classical
  by_cases hi : i < p.natDegree+1
  · exact ofFn_coeff_eq_val_of_lt _ hi
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (degree_applyCoeff f p) (by omega)),
    coeff_eq_zero_of_natDegree_lt (by omega),h]

variable (l : ℂ →ₗ[A] ℂ)

private theorem mul_apply (x : ℂ) (a : A) : l (x*(a:ℂ)) = l x * (a:ℂ) := by
  rw [mul_comm x,mul_comm (l x)]
  exact l.map_smul a x

def project (p : Polynomial (Polynomial ℂ)) : Polynomial (Polynomial ℂ) :=
  applyCoeff (applyCoeff l) p

private theorem coeff_project (p : Polynomial (Polynomial ℂ)) (i : ℕ) :
    (project l p).coeff i = applyCoeff l (p.coeff i) := by
  apply coeff_applyCoeff
  ext k
  rw [coeff_applyCoeff _ _ (map_zero l),coeff_zero,map_zero]

theorem coeffs_project (p : Polynomial (Polynomial ℂ)) (i j : ℕ) :
    ((project l p).coeff i).coeff j = l ((p.coeff i).coeff j) := by
  rw [coeff_project,coeff_applyCoeff _ _ (map_zero l)]

theorem outer_project (p : Polynomial (Polynomial ℂ)) : (project l p).natDegree ≤ p.natDegree :=
  degree_applyCoeff _ _

theorem inner_project (p : Polynomial (Polynomial ℂ)) (i : ℕ) :
    ((project l p).coeff i).natDegree ≤ (p.coeff i).natDegree := by
  rw [coeff_project]
  exact degree_applyCoeff _ _

private theorem eval_applyCoeff (p : Polynomial ℂ) (x : A) :
    (applyCoeff l p).eval (x:ℂ) = l (p.eval (x:ℂ)) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (degree_applyCoeff _ _)),eval_eq_sum_range,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [coeff_applyCoeff _ _ (map_zero l)]
  exact (mul_apply l _ (x^k)).symm

theorem eval_project (p : Polynomial (Polynomial ℂ)) (x y : A) :
    ((project l p).map (evalRingHom (y:ℂ))).eval (x:ℂ) =
      l ((p.map (evalRingHom (y:ℂ))).eval (x:ℂ)) := by
  rw [eval_map,eval_map,eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (outer_project l p)),
    eval₂_eq_sum_range,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [coeff_project]
  change (applyCoeff l _).eval _ * _ = _
  rw [eval_applyCoeff]
  exact (mul_apply l _ (x^k)).symm

/-- Project the coefficients to finitely many coordinates over the algebraic
numbers. At every algebraic input some projection detects a nonzero value. -/
theorem exists_coordinates (q : Polynomial (Polynomial ℂ)) :
    ∃ S : Finset (ℂ →ₗ[A] ℂ), (∀ l ∈ S, ∀ w, IsAlgebraic ℚ (l w)) ∧
      ∀ x y : A, (q.map (evalRingHom (y:ℂ))).eval (x:ℂ) ≠ 0 →
        ∃ l ∈ S, l ((q.map (evalRingHom (y:ℂ))).eval (x:ℂ)) ≠ 0 := by
  classical
  let b := Module.Free.chooseBasis A ℂ
  let L := fun i => (Algebra.linearMap A ℂ).comp (b.coord i)
  let T := q.support.biUnion (fun i =>
    (q.coeff i).support.biUnion (fun j => (b.repr ((q.coeff i).coeff j)).support))
  refine ⟨T.image L,?_,?_⟩
  · intro l hl w
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
    exact mem_algebraicClosure_iff.mp (b.coord i w).property
  intro x y h
  let z := (q.map (evalRingHom (y:ℂ))).eval (x:ℂ)
  have he : ∃ i, L i z ≠ 0 := by
    by_contra! hn
    apply h
    exact b.forall_coord_eq_zero_iff.mp (fun i => Subtype.ext (hn i))
  obtain ⟨i,hi⟩ := he
  have ht : i ∈ T := by
    by_contra hn
    have hz : project (L i) q = 0 := by
      ext j k
      rw [coeffs_project,coeff_zero,coeff_zero]
      by_cases hk : (q.coeff j).coeff k = 0
      · rw [hk,map_zero]
      have hj : q.coeff j ≠ 0 := fun he => hk (by rw [he,coeff_zero])
      have hf : b.repr ((q.coeff j).coeff k) i = 0 := by
        by_contra hc
        exact hn (Finset.mem_biUnion.mpr ⟨j,mem_support_iff.mpr hj,
          Finset.mem_biUnion.mpr ⟨k,mem_support_iff.mpr hk,Finsupp.mem_support_iff.mpr hc⟩⟩)
      exact congrArg (fun a : A => (a:ℂ)) hf
    apply hi
    unfold z
    rw [←eval_project,hz,Polynomial.map_zero,eval_zero]
  exact ⟨L i,Finset.mem_image.mpr ⟨i,ht,rfl⟩,hi⟩

end
end ZilberPink.IncidenceCount.BivariatePlaces

namespace ZilberPink.IncidenceCount

open Polynomial Precision.LineApprox BivariatePlaces
noncomputable section

local notation "A" => algebraicClosure ℚ ℂ

/-- No algebraicity hypothesis on the polynomials is needed if the
inputs and the value of the quotient are all algebraic. -/
theorem bivariate_height_complex (P Q : Polynomial (Polynomial ℂ))
    (m n : ℕ) (hp : P.natDegree ≤ m) (hq : Q.natDegree ≤ m)
    (hp' : ∀ i, (P.coeff i).natDegree ≤ n) (hq' : ∀ i, (Q.coeff i).natDegree ≤ n) :
    ∃ C : ℝ, ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y z : K),
      (Q.map (evalRingHom (y:ℂ))).eval (x:ℂ) ≠ 0 →
      (z:ℂ) = (P.map (evalRingHom (y:ℂ))).eval (x:ℂ) / (Q.map (evalRingHom (y:ℂ))).eval (x:ℂ) →
      absoluteHeight z ≤ m*absoluteHeight x + n*absoluteHeight y + C := by
  classical
  obtain ⟨S,hS,he⟩ := exists_coordinates Q
  have ha (l : S) (R : Polynomial (Polynomial ℂ)) (i j : ℕ) :
      IsAlgebraic ℚ (((project l.val R).coeff i).coeff j) := by
    rw [coeffs_project]
    exact hS l.val l.property _
  choose D hD using fun l : S =>
    bivariate_height (project l.val P) (project l.val Q) (ha l P) (ha l Q) m n
      ((outer_project l.val P).trans hp) ((outer_project l.val Q).trans hq)
      (fun i => (inner_project l.val _ i).trans (hp' i)) (fun i => (inner_project l.val _ i).trans (hq' i))
  obtain ⟨C,hC⟩ := (Set.finite_range D).bddAbove
  refine ⟨C,?_⟩
  intro K _ x y z hn hz
  let j : K → A := fun t =>
    ⟨(t:ℂ),mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) t).algHom K.val)⟩
  obtain ⟨l,hl,hq₁⟩ := he (j x) (j y) hn
  have ht (R : Polynomial (Polynomial ℂ)) :
      ((project l R).map (evalRingHom (y:ℂ))).eval (x:ℂ) =
        l ((R.map (evalRingHom (y:ℂ))).eval (x:ℂ)) := eval_project l R (j x) (j y)
  have hq₂ : ((project l Q).map (evalRingHom (y:ℂ))).eval (x:ℂ) ≠ 0 := by
    rw [ht]
    exact hq₁
  have hv : (z:ℂ) = ((project l P).map (evalRingHom (y:ℂ))).eval (x:ℂ) /
      ((project l Q).map (evalRingHom (y:ℂ))).eval (x:ℂ) := by
    rw [eq_div_iff hq₂,ht,ht,←(eq_div_iff hn).mp hz]
    exact (l.map_smul (j z) _).symm
  exact (hD ⟨l,hl⟩ K x y z hq₂ hv).trans (add_le_add_right (hC (Set.mem_range_self _)) _)

end
end ZilberPink.IncidenceCount
