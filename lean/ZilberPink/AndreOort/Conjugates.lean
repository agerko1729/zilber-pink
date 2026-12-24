import ZilberPink.CMClassPoints
import ZilberPink.CMIndexPeriods
import ZilberPink.CMSeparateNorm
import ZilberPink.CompactCounts.Embeddings
import ZilberPink.IsogenyHeightDomain
import ZilberPink.PeriodBounds.Counting
import ZilberPink.QuadraticSum.Height

/-!
# Joint conjugates controlled by the height of an image

An equivariant image can have smaller absolute degree. Since
all fibers of the full orbit projection have the same size,
an upper bound on the proportion of large conjugate values
transfers to the proportion in the original orbit.
-/

namespace ZilberPink.ConjugateCount

open Set Coordinates
noncomputable section
variable {m n : ℕ}

theorem exists_coordinateHeights {v : Vec n} (h : ∀ i, IsAlgebraic ℚ (v i)) :
    ∃ H, coordinateHeights v H := by
  let K := IntermediateField.adjoin ℚ (range v)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i,rfl⟩
    exact (h i).isIntegral)
  have : NumberField K := NumberField.of_module_finite ℚ K
  let w (i) : K := ⟨v i,IntermediateField.subset_adjoin ℚ _ (mem_range_self i)⟩
  obtain ⟨H,hH⟩ := Finite.exists_le (fun i => Precision.LineApprox.absoluteHeight (w i))
  exact ⟨H,fun i => ⟨h i,K,inferInstance,inferInstance,w i,
    isRoot_of_eval (w i) (minpoly.aeval ℚ (v i)),hH i⟩⟩

theorem coordinateHeights.degree_pos {v : Vec n} {H : ℝ} (h : coordinateHeights v H) :
    0 < coordinateDegree v := by
  obtain ⟨F,hF,hf,_⟩ := tuple_embeddings h
  rw [← hF]
  exact Finset.card_pos.mpr ⟨v,(hf v).mpr ⟨RingEquiv.refl ℂ,rfl⟩⟩

theorem logarithmic_packet (S : Finset ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {m n : ℕ} (f : Vec m → Vec n),
      (∀ (σ : ℂ ≃+* ℂ) v, f (σ ∘ v) = σ ∘ f v) →
      ∀ (v : Vec m) {H : ℝ}, (∀ i, IsAlgebraic ℚ (v i)) → 0 ≤ H → coordinateHeights (f v) H →
        ∃ E : Finset (Vec m), δ * coordinateDegree v ≤ E.card ∧ ∀ u ∈ E,
          (∃ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) ∧ σ ∘ v = u) ∧
          ∀ i, Real.log (max 1 ‖f u i‖) ≤ (n * H + 1) / δ := by
  classical
  obtain ⟨c,hc,hb⟩ := bounded_tuples S
  let δ := c / 2
  have hδ : 0 < δ := half_pos hc
  refine ⟨δ,hδ,?_⟩
  intro m n f hf v H ha hH hw
  obtain ⟨K,hv⟩ := exists_coordinateHeights ha
  obtain ⟨F,hF,hσ⟩ := hb hv
  let L := ((n:ℝ)*H + 1) / δ
  have hl : 0 < L := by unfold L; positivity
  let g := fun w : Vec n => ∑ i, Real.posLog ‖w i‖
  let E := F.filter (fun u => g (f u) ≤ L)
  let D := F \ E
  have hd : (D.card:ℝ) ≤ δ * coordinateDegree v := by
    by_contra! hdc
    have ht := degree_projection f v hf hv hw D (fun u hu =>
      let ⟨_,σ,_,hh⟩ := hσ u (Finset.mem_sdiff.mp hu).1; ⟨σ,hh⟩) hdc.le
    obtain ⟨A,hA,hj,hh⟩ := tuple_embeddings hw
    have hB : D.image f ⊆ A := by
      intro z hz
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨_,σ,_,rfl⟩ := hσ u (Finset.mem_sdiff.mp hu).1
      exact (hj _).mpr ⟨σ,(hf σ v).symm⟩
    have he : (δ * coordinateDegree (f v)) * L ≤ (n:ℝ)*H*coordinateDegree (f v) := calc
      _ ≤ (D.image f).card * L := mul_le_mul_of_nonneg_right ht hl.le
      _ = ∑ _ ∈ D.image f, L := by simp
      _ ≤ ∑ z ∈ D.image f, g z := Finset.sum_le_sum fun z hz => by
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hu
        exact le_of_not_ge fun h => hn (Finset.mem_filter.mpr ⟨hu,h⟩)
      _ ≤ ∑ z ∈ A, g z := Finset.sum_le_sum_of_subset_of_nonneg hB
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => Real.posLog_nonneg)
      _ ≤ _ := by rwa [hA] at hh
    rw [mul_right_comm,show δ * L = (n:ℝ)*H + 1 from mul_div_cancel₀ _ hδ.ne'] at he
    have := le_of_mul_le_mul_right he (Nat.cast_pos.mpr hw.degree_pos)
    linarith only [this]
  have he : (D.card:ℝ) + E.card = F.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (show E ⊆ F from Finset.filter_subset _ _)
  refine ⟨E,?_,fun u hu => ⟨(hσ u (Finset.mem_filter.mp hu).1).2,fun i => ?_⟩⟩
  · unfold δ at hd ⊢
    linarith only [hF,hd,he]
  have hi : Real.posLog ‖f u i‖ ≤ L := (Finset.single_le_sum
    (fun k _ => Real.posLog_nonneg (x:=‖f u k‖)) (Finset.mem_univ i)).trans (Finset.mem_filter.mp hu).2
  rcases le_total ‖f u i‖ 1 with h|h
  · rw [max_eq_left h,Real.log_one]; exact hl.le
  rw [max_eq_right h]
  exact (le_max_right _ _).trans hi

end
end ZilberPink.ConjugateCount

/-!
## A primitive quadratic equation for a reduced CM period

On the standard fundamental domain the absolute values of
all three coefficients are bounded by the absolute discriminant.
The logarithm of the modular invariant controls the imaginary part.
-/

namespace ZilberPink.Legendre.CM

open Delta
open scoped UpperHalfPlane
noncomputable section

theorem Equation.reduced_coefficients {z : ℍ} {m : ℕ} {a b c : ℤ}
    (h : Equation m z a b c) (hz : z ∈ ModularGroup.fd) :
    |a| ≤ (m:ℤ) ∧ |b| ≤ (m:ℤ) ∧ |c| ≤ (m:ℤ) := by
  have hi : 1 ≤ 2*z.im := by
    nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz,z.im_pos]
  have ha : (0:ℝ) < a := Int.cast_pos.mpr h.pos
  have hm : (1:ℝ) ≤ m := Nat.one_le_cast.mpr h.m_pos
  have hu : (a:ℝ) ≤ m := calc
    _ ≤ 2*z.im*a := le_mul_of_one_le_left ha.le hi
    _ = Real.sqrt m := by rw [h.sqrt_eq]; change _ = 2*(a:ℝ)*z.im; ring
    _ ≤ _ := Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ hm (by decide)⟩
  have hu' : a ≤ (m:ℤ) := by exact_mod_cast hu
  have hb : |b| ≤ a := by
    have hr : |z.re| ≤ 1/2 := hz.2
    have hh := (eq_div_iff (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0)
      (Int.cast_ne_zero.mpr h.pos.ne'))).mp h.eq_root
    have hp := congrArg Complex.re hh
    simp [Complex.mul_re,Complex.mul_im] at hp
    have hv : |(b:ℝ)| ≤ a := by
      rw [← abs_neg,← hp,abs_mul,abs_of_pos (by positivity : 0 < 2*(a:ℝ))]
      exact (mul_le_mul_of_nonneg_right hr (by positivity)).trans_eq (by ring)
    exact_mod_cast hv
  have hb' : b^2 ≤ a^2 := by
    rw [← sq_abs b]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hc : a*c ≤ a*(m:ℤ) := by
    have h₁ := mul_le_mul_of_nonneg_left hu' h.pos.le
    have h₂ := le_mul_of_one_le_left (show (0:ℤ) ≤ m by positivity) (show 1 ≤ a from h.pos)
    nlinarith only [h.discr,h₁,h₂,hb',mul_pos h.pos h.c_pos]
  rw [abs_of_pos h.pos,abs_of_pos h.c_pos]
  exact ⟨hu',hb.trans hu',le_of_mul_le_mul_left hc h.pos⟩

theorem reduced_period :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ exceptional, ∃ z : ℍ, z ∈ ModularGroup.fd ∧
      J z + 768 = jInvariant x ∧ z.im ≤ K * (1 + Real.log (max 1 ‖jInvariant x‖)) ∧
      ∃ a b c : ℤ, Equation (discIndex x) z a b c ∧ Primitive a b c ∧
        |a| ≤ (discIndex x:ℤ) ∧ |b| ≤ (discIndex x:ℤ) ∧ |c| ≤ (discIndex x:ℤ) := by
  obtain ⟨K,hK,h⟩ := IsogenyHeight.log_lower
  refine ⟨K,hK,fun x hx => ?_⟩
  have hp := Patch.covers hx.1 hx.2.1
  let w : ℍ := ⟨(Patch.pick x).value x,(Patch.pick x).positive_value hp⟩
  obtain ⟨g,hg⟩ := ModularGroup.exists_smul_mem_fd w
  let z := g • w
  have he : J z + 768 = jInvariant x := by
    rw [show J z = J w from modular_J.action g w]
    exact J_patch _ hp
  obtain ⟨a,b,c,hc,ht⟩ := primitivePoints_of_jInvariant hx z.im_pos he
  have hh := h z
  rw [he] at hh
  refine ⟨z,hg,he,hh.trans ?_,a,b,c,hc,ht,hc.reduced_coefficients hg⟩
  rw [mul_add,mul_one]
  exact add_le_add_right (le_mul_of_one_le_left (Real.log_nonneg (le_max_left ..)) hK) _

end
end ZilberPink.Legendre.CM

/-!
## Simultaneous CM conjugates on powers of the Legendre line

Use the degree of the field generated by the Legendre parameters.
The degrees of their individual invariants are no larger. The
singular modulus height estimate then bounds the archimedean
logarithms on a fixed proportion of the joint conjugates, even
when prescribed complex constants must remain fixed.
-/

namespace ZilberPink.Legendre.CM

open Set Coordinates ConjugateCount
noncomputable section
variable {n : ℕ} {v : Vec n}

theorem cm_degree_pos (hv : ∀ i, v i ∈ exceptional) : 0 < coordinateDegree v := by
  obtain ⟨H,hH⟩ := exists_coordinateHeights (fun i => exceptional_algebraic (hv i))
  exact hH.degree_pos

private theorem invariant_degree_le (hv : ∀ i, v i ∈ exceptional) (i : Fin n) :
    (minpoly ℚ (jInvariant (v i))).natDegree ≤ coordinateDegree v := by
  let K := IntermediateField.adjoin ℚ (range v)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨j,rfl⟩
    exact (exceptional_algebraic (hv j)).isIntegral)
  let x : K := ⟨v i,IntermediateField.subset_adjoin ℚ _ (mem_range_self i)⟩
  let y : K := 256 * (1-x+x^2)^3 / (x^2 * (1-x)^2)
  have he : K.val y = jInvariant (v i) := by
    simp only [y,map_div₀,map_mul,map_ofNat,map_pow,map_add,map_sub,map_one]
    rfl
  have hi : IsIntegral ℚ (jInvariant (v i)) := (exceptional_integral_j (hv i)).tower_top
  rw [← IntermediateField.adjoin.finrank hi]
  exact IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.mpr
    (show jInvariant (v i) ∈ K from he ▸ y.property))

theorem discriminant_joint_degree :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (v : Vec n), (∀ i, v i ∈ exceptional) →
      ∀ i, (discIndex (v i):ℝ) ≤ C * (coordinateDegree v:ℝ)^4 := by
  obtain ⟨C,hC,h⟩ := discriminant_power
  refine ⟨C,hC,fun {_} v hv i => (h _ (hv i)).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (invariant_degree_le hv i)) 4) hC.le

theorem finite_cm_degree (n D : ℕ) :
    {v : Vec n | (∀ i, v i ∈ exceptional) ∧ coordinateDegree v ≤ D}.Finite := by
  obtain ⟨C,hC,h⟩ := discriminant_joint_degree
  obtain ⟨M,hM⟩ := exists_nat_ge (C * (D:ℝ)^4)
  apply (Set.Finite.pi' (fun _ : Fin n => finite_discIndex M)).subset
  rintro v ⟨hv,hd⟩ i
  refine ⟨hv i,Nat.cast_le.mp ((h v hv i).trans (?_ : _ ≤ (M:ℝ)))⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hd) 4)
    hC.le).trans hM

/-- The logarithmic cutoff can use any positive real exponent.
The polynomial discriminant bound uses the fixed exponent four.
The degree counts the joint Legendre parameters before passing
to the invariants. -/
theorem cm_packet (n : ℕ) (S : Finset ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ v : Vec n, (∀ i, v i ∈ exceptional) →
      ∃ E : Finset (Vec n), δ * coordinateDegree v ≤ E.card ∧ ∀ u ∈ E,
        (∃ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) ∧ σ ∘ v = u) ∧
        ∀ i, u i ∈ exceptional ∧ Real.log (max 1 ‖jInvariant (u i)‖) ≤ C * (coordinateDegree v:ℝ)^ε ∧
          (discIndex (u i):ℝ) ≤ C * (coordinateDegree v:ℝ)^4 := by
  obtain ⟨δ,hδ,hpacket⟩ := logarithmic_packet S
  obtain ⟨A,hA,ha⟩ := singular_height_subpower ε hε
  obtain ⟨B,hB,hb⟩ := discriminant_joint_degree
  let C := max (((n:ℝ)*A+1)/δ) B
  refine ⟨δ,C,hδ,hB.trans_le (le_max_right ..),fun v hv => ?_⟩
  let d : ℝ := coordinateDegree v
  have hd : 1 ≤ d := Nat.one_le_cast.mpr (cm_degree_pos hv)
  let f := fun u : Vec n => jInvariant ∘ u
  have hf (σ : ℂ ≃+* ℂ) (u : Vec n) : f (σ ∘ u) = σ ∘ f u :=
    funext fun i => (map_jInvariant σ (u i)).symm
  have hh : coordinateHeights (f v) (A * d^ε) := by
    intro i
    have hi : jInvariant (v i) ∈ Andre.singular := Andre.singular_eq.symm ▸ mem_image_of_mem _ (hv i)
    obtain ⟨h₁,h₂⟩ := ha _ hi
    exact ⟨h₁,h₂.mono (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (invariant_degree_le hv i)) hε.le) hA)⟩
  obtain ⟨E,hE,he⟩ := hpacket f hf v (fun i => exceptional_algebraic (hv i)) (by positivity) hh
  have ht : ((n:ℝ) * (A * d^ε) + 1) / δ ≤ C * d^ε := calc
    _ ≤ ((n:ℝ) * A + 1) * d^ε / δ := by
      rw [add_mul,one_mul,mul_assoc]
      exact div_le_div_of_nonneg_right (add_le_add_right (Real.one_le_rpow hd hε.le) _) hδ.le
    _ = ((n:ℝ) * A + 1) / δ * d^ε := (div_mul_eq_mul_div ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  refine ⟨E,hE,fun u hu => ?_⟩
  obtain ⟨⟨σ,hσ,rfl⟩,hℓ⟩ := he _ hu
  refine ⟨⟨σ,hσ,rfl⟩,fun i => ⟨exceptional_stable (hv i) σ,(hℓ i).trans ht,?_⟩⟩
  rw [Function.comp_apply,discIndex_stable (hv i) σ]
  exact (hb v hv i).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

end
end ZilberPink.Legendre.CM

/-!
## Rational coordinates of a reduced CM witness

The two conjugate roots have rational sum and product. The
integer quadratic and the shift control the common denominator
after dividing the product by the square of the shifted index.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

theorem BoundedRatios.of_entries {r : ℕ} {v : Vec r} {L : ℝ} (hL : 1 ≤ L)
    (h : ∀ i, ∃ d a : ℤ, d ≠ 0 ∧ (d:ℂ) * v i = a ∧ ‖(d:ℂ)‖ ≤ L ∧ ‖(a:ℂ)‖ ≤ L) :
    BoundedRatios v (L^(r+1)) := by
  classical
  choose d a hd ha hb hc using h
  have hprod (s : Finset (Fin r)) : ‖((∏ i ∈ s, d i : ℤ):ℂ)‖ ≤ L^r := by
    rw [Int.cast_prod,norm_prod]
    calc
      _ ≤ ∏ _ ∈ s, L := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hb i)
      _ = L^s.card := by simp
      _ ≤ L^r := pow_le_pow_right₀ hL (by simpa using s.card_le_univ)
  refine ⟨∏ i, d i,Finset.prod_ne_zero_iff.mpr (fun i _ => hd i),
    (hprod _).trans (pow_le_pow_right₀ hL (Nat.le_succ _)),fun i => ?_⟩
  let c := ∏ j ∈ Finset.univ.erase i, d j
  refine ⟨c * a i,?_,?_⟩
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),Int.cast_mul,mul_assoc,ha,Int.cast_mul]
  rw [Int.cast_mul,norm_mul,pow_succ]
  exact mul_le_mul (hprod _) (hc i) (norm_nonneg _) (by positivity)

end ZilberPink.Coordinates.HorizontalDimension

namespace ZilberPink.Legendre.CM

open Coordinates HorizontalDimension
open scoped ComplexConjugate
noncomputable section

theorem Equation.conjugate_sum_product {d : ℕ} {a b c : ℤ} {u : ℂ} (h : Equation d u a b c) :
    (a:ℂ) * (u + conj u) = -b ∧ (a:ℂ) * (u * conj u) = c := by
  have hc := congrArg (starRingEnd ℂ) h.root
  simp only [map_add,map_mul,map_intCast,map_pow,map_zero] at hc
  have hu : u - conj u ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    simp only [Complex.sub_im,Complex.conj_im,Complex.zero_im] at hh
    linarith only [hh,h.upper]
  have hs : (u - conj u) * ((a:ℂ) * (u + conj u) + b) = 0 := by
    linear_combination h.root - hc
  have ht := (mul_eq_zero.mp hs).resolve_left hu
  refine ⟨eq_neg_of_add_eq_zero_left ht,?_⟩
  linear_combination u*ht - h.root

/-- The exponent depends only on the number of coordinates and
the exponent in the bounds on the quadratic coefficients. -/
theorem cm_ratios {k m : ℕ} {u v : Vec k} {H : ℝ} (hH : 2 ≤ H)
    (hv : ∀ i, v i = conj (u i))
    (he : ∀ i, ∃ (d : ℕ) (a b c : ℤ), Equation d (u i) a b c ∧
      |(a:ℝ)| ≤ H^m ∧ |(b:ℝ)| ≤ H^m ∧ |(c:ℝ)| ≤ H^m)
    (n : Fin k → ℕ) (hn : ∀ i, (n i:ℝ) + 1 ≤ H^2) :
    BoundedRatios (Fin.append (u+v) (fun i => u i * v i / (n i + 1 : ℂ)^2))
      (H^((m+4)*(k+k+1))) := by
  have h₁ : 1 ≤ H := one_le_two.trans hH
  have h₂ : H^m ≤ H^(m+4) := pow_le_pow_right₀ h₁ (by omega)
  rw [pow_mul]
  apply BoundedRatios.of_entries (one_le_pow₀ h₁)
  intro l
  induction l using Fin.addCases with
  | left i =>
    obtain ⟨d,a,b,c,h,ha,hb,_⟩ := he i
    refine ⟨a,-b,h.pos.ne',?_,?_,?_⟩
    · rw [Fin.append_left,Pi.add_apply,hv,Int.cast_neg]
      exact h.conjugate_sum_product.1
    · simpa only [Complex.norm_intCast] using ha.trans h₂
    simpa only [Int.cast_neg,norm_neg,Complex.norm_intCast] using hb.trans h₂
  | right i =>
    obtain ⟨d,a,b,c,h,ha,_,hc⟩ := he i
    let N : ℤ := n i + 1
    have hN : 0 < N := by unfold N; positivity
    have hN' : (N:ℂ) = n i + 1 := by simp [N]
    refine ⟨a * N^2,c,mul_ne_zero h.pos.ne' (pow_ne_zero _ hN.ne'),?_,?_,?_⟩
    · rw [Fin.append_right,hv,Int.cast_mul,Int.cast_pow,← hN',mul_assoc,
        mul_div_cancel₀ _ (pow_ne_zero _ (Int.cast_ne_zero.mpr hN.ne'))]
      exact h.conjugate_sum_product.2
    · have hh : ‖(N:ℂ)‖ ≤ H^2 := by
        rw [Complex.norm_intCast,abs_of_pos (Int.cast_pos.mpr hN)]
        simpa [N] using hn i
      have ht := pow_le_pow_left₀ (norm_nonneg _) hh 2
      rw [← pow_mul] at ht
      rw [Int.cast_mul,Int.cast_pow,norm_mul,norm_pow,Complex.norm_intCast,pow_add]
      exact mul_le_mul ha ht (by positivity) (by positivity)
    simpa only [Complex.norm_intCast] using hc.trans h₂

end
end ZilberPink.Legendre.CM
