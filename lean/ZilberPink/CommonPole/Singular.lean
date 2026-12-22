import ZilberPink.CMFundamentalBound
import ZilberPink.CMIndexClasses
import ZilberPink.CommonPole.Infinity
import ZilberPink.CommonPole.Interior

/-! Degree and size bounds for the conjugates of a singular modulus. -/

namespace ZilberPink.IncidenceCount

open Filter Legendre Legendre.Delta Legendre.CM
open scoped Topology
noncomputable section

theorem degree_bound {x : ℂ} (hx : x ∈ exceptional) :
    (minpoly ℚ (jInvariant x)).natDegree ≤ (2*discIndex x+1)^2 := by
  classical
  rw [degree_jInvariant hx]
  let m := discIndex x
  let S := Finset.Icc (-(m:ℤ)) m
  let T := (S ×ˢ S).image (fun t => J (formRoot m t.1 t.2)+768)
  have h : singularValues m ⊆ ↑T := by
    rintro _ ⟨z,⟨a,b,c,he,_⟩,rfl⟩
    obtain ⟨u,v,hu,hu',hv,hj⟩ := modular_J.reduced_value he
    refine Finset.mem_image.mpr ⟨(u,v),Finset.mem_product.mpr ?_,congrArg (·+768) hj.symm⟩
    exact ⟨Finset.mem_Icc.mpr ⟨by omega,hu'⟩,Finset.mem_Icc.mpr (abs_le.mp (hv.trans hu'))⟩
  have hc : S.card = 2*m+1 := by unfold S;rw [Int.card_Icc];omega
  calc
    _ ≤ T.card := by simpa using Set.ncard_le_ncard h T.finite_toSet
    _ ≤ (S ×ˢ S).card := Finset.card_image_le
    _ = _ := by rw [Finset.card_product,hc,pow_two]

theorem conjugate_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : ℂ}, x ∈ exceptional → ∀ σ : ℂ ≃+* ℂ,
      ‖σ (jInvariant x)‖ ≤ Real.exp (Real.pi*Real.sqrt (discIndex x)) + C := by
  obtain ⟨C,hC,h,_⟩ := estimate_domain 768
  refine ⟨C,hC,fun {x} hx σ => ?_⟩
  have hs : σ (jInvariant x) ∈ singularValues (discIndex x) := by
    rw [←conjugates_jInvariant hx];exact ⟨σ,rfl⟩
  obtain ⟨z,hz,he⟩ := hs
  have hp := primitivePoints_subset _ hz
  let t : UpperHalfPlane := ⟨z,points_upper hp⟩
  obtain ⟨g,hg⟩ := ModularGroup.exists_smul_mem_fd t
  obtain ⟨a,b,c,ha⟩ := points_frac hp g
  rw [frac_smul g t] at ha
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast (show (1:ℤ) ≤ a by have := ha.pos;omega)
  change J z + 768 = _ at he
  rw [←he,show J z = J (↑(g • t)) from (modular_J.action g t).symm]
  refine (h _ hg).trans (add_le_add_left (Real.exp_le_exp.mpr ?_) _)
  rw [ha.sqrt_eq]
  change 2*Real.pi*(g • t).im ≤ Real.pi*(2*(a:ℝ)*(g • t).im)
  nlinarith only [mul_le_mul_of_nonneg_right ha' (show 0 ≤ 2*Real.pi*(g • t).im by have := (g • t).im_pos; positivity)]

end
end ZilberPink.IncidenceCount

/-! A sufficiently short displacement near a monic quadratic period
forces an integral fractional transformation to fix that period. -/

namespace ZilberPink.IncidenceCount

open Legendre.CM
noncomputable section

theorem fixes_near_quadratic {z w v : ℂ} {A : MatZ} {b c : ℤ} {δ Y : ℝ}
    (hquad : z^2+(b:ℂ)*z+c=0) (hz : 1 ≤ z.im) (ha : 0 < A.det) (he : frac A w = v)
    (hY : 1 ≤ Y) (hn : ‖z‖ ≤ Y) (hw : ‖w-z‖ ≤ δ) (hv : ‖v-z‖ ≤ δ) (hd : δ ≤ 1/2)
    (hsmall : 100*(A.det:ℝ)*(Y+2)^4*δ < 1) : frac A z = z := by
  have hh {u : ℂ} (hu : ‖u-z‖ ≤ δ) : 1/2 ≤ u.im ∧ ‖u‖ ≤ Y+1 := by
    have h := (Complex.abs_im_le_norm _).trans hu
    rw [Complex.sub_im,abs_le] at h
    constructor <;> linarith [norm_sub_norm_le u z]
  let K := 2*(A.det:ℝ)*(Y+1)^2
  have hK : 0 ≤ K := by unfold K; positivity
  have hδ := (norm_nonneg _).trans hw
  have hA (i j) : ‖(A i j:ℂ)‖ ≤ K := by
    simpa [Complex.norm_intCast,K] using match_entry_bound (by norm_num : (0:ℝ) < 1/2)
      (by linarith : 1 ≤ Y+1) (hh hw).1 (hh hv).1 (hh hw).2 (hh hv).2 ha he i j
  have hr : ‖Legendre.CM.row A z 1‖ ≤ K*(Y+2) := by
    refine (norm_add_le ..).trans ?_
    rw [norm_mul]
    nlinarith only [mul_le_mul (hA 1 0) hn (norm_nonneg _) hK,hA 1 1,hK]
  have ht : ‖(A 0 0:ℂ)-v*A 1 0‖ ≤ K*(Y+2) := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul]
    nlinarith only [mul_le_mul (hh hv).2 (hA 1 0) (norm_nonneg _) (by linarith),hA 0 0]
  let P := Legendre.CM.row A z 0 - z*Legendre.CM.row A z 1
  have hP : P = (z-w)*((A 0 0:ℂ)-v*A 1 0) + (v-z)*Legendre.CM.row A z 1 := by
    have h := (div_eq_iff (row_ne ha (by linarith [(hh hw).1]))).mp he
    simp only [P,Legendre.CM.row] at *
    linear_combination h
  have hp : ‖P‖ < 1 := by
    rw [hP]
    refine (norm_add_le ..).trans_lt ?_
    rw [norm_mul,norm_mul,norm_sub_rev z w]
    calc
      _ ≤ δ*(K*(Y+2)) + δ*(K*(Y+2)) := add_le_add
        (mul_le_mul hw ht (norm_nonneg _) hδ) (mul_le_mul hv hr (norm_nonneg _) hδ)
      _ = 4*(A.det:ℝ)*((Y+1)^2*(Y+2))*δ := by unfold K; ring
      _ ≤ 100*(A.det:ℝ)*(Y+2)^4*δ := by
        rw [show (Y+2)^4 = (Y+2)^2*(Y+2)^2 by ring]
        gcongr <;> nlinarith
      _ < _ := hsmall
  have hq : P = (↑(A 0 0-A 1 1+b*A 1 0):ℂ)*z+↑(A 0 1+c*A 1 0) := by
    simp only [P,Legendre.CM.row,Int.cast_sub,Int.cast_add,Int.cast_mul]
    linear_combination -(A 1 0:ℂ)*hquad
  rw [hq] at hp
  exact (div_eq_iff (row_ne ha (by linarith))).mpr (sub_eq_zero.mp (hq.trans (short_linear hz hp).2))

end
end ZilberPink.IncidenceCount

/-! If `P` is nonconstant and monic over ℤ and `P(t) / den` is a singular
modulus with `den` a nonzero integer, then `t` is integral. We bound its degree and
the size of its conjugates in terms of the CM discriminant. -/

namespace ZilberPink.IncidenceCount

open Legendre CM Delta ModularValuation Polynomial Filter
open scoped Topology
noncomputable section

variable {den : ℤ} {P Q R : Polynomial ℤ} {x t : ℂ}

theorem cm_poly_degree (hden : den ≠ 0) (hP : P.Monic) (hd : 0 < P.natDegree)
    (hx : x ∈ exceptional) (ht : modularValue den t P = jInvariant x) :
    IsIntegral ℤ t ∧ (minpoly ℚ t).natDegree ≤ (2*discIndex x+1)^2 * P.natDegree := by
  let y := jInvariant x*(den:ℂ)
  have ht' : aeval t P = y := (div_eq_iff (Int.cast_ne_zero.mpr hden)).mp ht
  have hj := exceptional_integral_j hx
  have hi : IsIntegral ℤ y := hj.mul (intCast_mem (integralClosure ℤ ℂ) den)
  have hh : (minpoly ℚ y).natDegree ≤ (minpoly ℚ (jInvariant x)).natDegree := by
    let K := IntermediateField.adjoin ℚ {jInvariant x}
    letI := IntermediateField.adjoin.finiteDimensional (hj.tower_top (A:=ℚ))
    have hy : y ∈ K := K.mul_mem (IntermediateField.mem_adjoin_simple_self ℚ _) (intCast_mem K den)
    have h := IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.mpr hy)
    rw [IntermediateField.adjoin.finrank (hi.tower_top (A:=ℚ)),
      show Module.finrank ℚ K = _ from IntermediateField.adjoin.finrank (hj.tower_top (A:=ℚ))] at h
    exact h
  let F := (minpoly ℤ y).comp P
  have hF : F.Monic := by
    rw [Monic,show F = _ from rfl,leadingCoeff_comp hd.ne',(minpoly.monic hi).leadingCoeff,hP.leadingCoeff,one_pow,mul_one]
  have he : aeval t F = 0 := by rw [show F = _ from rfl,aeval_comp,ht',minpoly.aeval]
  have he' : aeval t (F.map (algebraMap ℤ ℚ)) = 0 := by rw [aeval_map_algebraMap,he]
  refine ⟨⟨F,hF,he⟩,(natDegree_le_of_dvd (minpoly.dvd ℚ t he') (hF.map _).ne_zero).trans ?_⟩
  rw [hF.natDegree_map,show F = _ from rfl,natDegree_comp,←(minpoly.monic hi).natDegree_map (algebraMap ℤ ℚ),
    ←minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi]
  exact Nat.mul_le_mul_right _ (hh.trans (degree_bound hx))

private theorem inverse_size (hP : P.Monic) (hd : 0 < P.natDegree) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t : ℂ, ‖t‖ ≤ B+2*‖aeval t P‖ := by
  let f := fun s : ℂ => aeval s P.reverse
  have hf : ContinuousAt f 0 := by unfold f;fun_prop
  have hf₀ : f 0 = 1 := by unfold f;rw [←coeff_zero_eq_aeval_zero',coeff_zero_reverse,hP.leadingCoeff,map_one]
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hf.norm.tendsto.eventually
    (lt_mem_nhds (show 1/2 < ‖f 0‖ by rw [hf₀,norm_one];norm_num)))
  let B := max 1 r⁻¹
  have hB : 1 ≤ B := le_max_left ..
  refine ⟨B,hB,fun t => ?_⟩
  by_cases ht : ‖t‖ ≤ B
  · exact ht.trans (le_add_of_nonneg_right (by positivity))
  have hp := zero_lt_one.trans (hB.trans_lt (lt_of_not_ge ht))
  have hi : dist t⁻¹ 0 < r := by
    rw [dist_zero_right,norm_inv,inv_lt_comm₀ hp hr]
    exact (le_max_right ..).trans_lt (lt_of_not_ge ht)
  have he := reverse_eq P (inv_ne_zero (norm_pos_iff.mp hp))
  rw [inv_inv,inv_pow,div_inv_eq_mul] at he
  have hh := mul_le_mul (h hi).le (le_self_pow₀ (hB.trans (le_of_not_ge ht)) hd.ne')
    (norm_nonneg t) (norm_nonneg (f t⁻¹))
  rw [he,norm_mul,norm_pow]
  unfold f at hh
  linarith

/-- The least determinant joining two polynomial values is
bounded polynomially in the discriminant of the CM value. -/
theorem cm_poly_pair_index {e : ℤ} (hden : den ≠ 0) (he : e ≠ 0)
    (hP : P.Monic) (hd : 0 < P.natDegree) (Q R : Polynomial ℤ) :
    ∃ C : ℝ, ∃ k : ℕ, 0 < C ∧ ∀ {x t : ℂ} {N : ℕ},
      x ∈ exceptional → modularValue den t P = jInvariant x → 0 < N →
      Correspondence N (modularValue e t Q) (modularValue e t R) →
      (∀ M, 0 < M → Correspondence M (modularValue e t Q) (modularValue e t R) → N ≤ M) →
      (N:ℝ) ≤ C*(1+(discIndex x:ℝ))^k := by
  obtain ⟨A,hA,hg⟩ := conjugate_bound
  obtain ⟨D,hD,hd'⟩ := inverse_size hP hd
  obtain ⟨C,k,hC,hi⟩ := integral_poly_index_le he (max Q.natDegree R.natDegree)
  let E := ‖(den:ℂ)‖
  have hE : 1 ≤ E := by unfold E;rw [Complex.norm_intCast];exact_mod_cast Int.one_le_abs hden
  let B := max (D+2*E*(A+1)) (max (coeffSize Q) (coeffSize R))
  have hb : D+2*E*(A+1) ≤ B := le_max_left ..
  have hbE : 2*E ≤ B := by nlinarith only [hb,hD,hA,hE]
  have hB : 2 ≤ B := by linarith
  let L := 2+Real.log B+Real.pi
  have hlog := Real.log_nonneg (by linarith : 1 ≤ B)
  have hL : 0 < L := by unfold L;positivity
  refine ⟨C*(4*(P.natDegree:ℝ)*L)^k,3*k,by positivity,?_⟩
  intro x t N hx ht hN hn hm
  let m : ℝ := discIndex x
  have hm₀ : 0 ≤ m := Nat.cast_nonneg _
  let V := Real.exp (Real.pi*Real.sqrt m)
  have hV : 1 ≤ V := Real.one_le_exp (by positivity)
  have hb' : B ≤ B*V := le_mul_of_one_le_right (by positivity) hV
  obtain ⟨hint,hdeg⟩ := cm_poly_degree hden hP hd hx ht
  have hs (σ : ℂ ≃+* ℂ) : ‖σ t‖ ≤ B*V := by
    have hh := hd' (σ t)
    have ht' : aeval t P = jInvariant x*(den:ℂ) := (div_eq_iff (Int.cast_ne_zero.mpr hden)).mp ht
    have eqn : aeval (σ t) P = σ (jInvariant x)*(den:ℂ) := by
      rw [show aeval (σ t) P = σ (aeval t P) from aeval_algHom_apply σ.toRingHom.toIntAlgHom t P,
        ht',map_mul,map_intCast]
    rw [eqn,norm_mul] at hh
    have hv : ‖σ (jInvariant x)‖ * E ≤ (V+A)*E := mul_le_mul_of_nonneg_right (hg hx σ) (by linarith)
    have he := le_mul_of_one_le_right (sub_nonneg.mpr hbE) hV
    change ‖σ t‖ ≤ D+2*(‖σ (jInvariant x)‖*E) at hh
    nlinarith only [hh,he,hv,hb]
  have hv := hi (le_max_left ..) (le_max_right ..) hint (hB.trans hb')
    (((le_max_left ..).trans (le_max_right ..)).trans hb')
    (((le_max_right ..).trans (le_max_right ..)).trans hb') hs hN hn hm
  have hdg : ((minpoly ℚ t).natDegree:ℝ) ≤ 4*P.natDegree*(1+m)^2 := by
    have ht : ((minpoly ℚ t).natDegree:ℝ) ≤ (2*m+1)^2*P.natDegree := by unfold m; exact_mod_cast hdeg
    rw [mul_right_comm 4]
    exact ht.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hm₀]) (by positivity))
  have hl : 2+Real.log (B*V) ≤ L*(1+m) := by
    have hh : Real.sqrt m ≤ 1+m := by nlinarith [Real.sq_sqrt hm₀]
    unfold L V
    rw [Real.log_mul (by positivity) (by positivity),Real.log_exp]
    nlinarith only [mul_le_mul_of_nonneg_left hh Real.pi_pos.le,mul_nonneg hlog hm₀,hm₀]
  refine hv.trans ?_
  rw [pow_mul,mul_assoc C,←mul_pow,
    show 4*(P.natDegree:ℝ)*L*(1+m)^3 = 4*P.natDegree*(1+m)^2*(L*(1+m)) by ring]
  have hp := Real.log_nonneg (by linarith : 1 ≤ B*V)
  gcongr

theorem finite_poly_index (hden : den ≠ 0) (hP : P.Monic) (hd : 0 < P.natDegree) (m : ℕ) :
    {t : ℂ | ∃ x ∈ exceptional, discIndex x ≤ m ∧ modularValue den t P = jInvariant x}.Finite := by
  let Q := P.map (algebraMap ℤ ℂ)
  have h (x : ℂ) : {t : ℂ | modularValue den t P = jInvariant x}.Finite := by
    have he : Q ≠ Polynomial.C (jInvariant x*(den:ℂ)) := by
      intro e
      have hh := congrArg natDegree e
      rw [show Q = _ from rfl,hP.natDegree_map,natDegree_C] at hh
      omega
    refine (finite_setOf_isRoot (sub_ne_zero.mpr he)).subset fun t ht => ?_
    rw [Set.mem_setOf_eq,IsRoot.def,eval_sub,eval_C,show Q = _ from rfl,eval_map,sub_eq_zero]
    exact (div_eq_iff (Int.cast_ne_zero.mpr hden)).mp ht
  apply ((finite_discIndex m).biUnion (fun x _ => h x)).subset
  rintro t ⟨x,hx,hm,he⟩
  exact Set.mem_iUnion₂.mpr ⟨x,⟨hx,hm⟩,he⟩

/-- Parameters above a principal value escape every polynomial
bound in the discriminant, uniformly over all roots of `P(t) = den * j`. -/
theorem principal_poly (hden : den ≠ 0) (P : Polynomial ℤ) (B : ℝ) (k : ℕ)
    {U : ℂ → Prop} (hU : ∀ᶠ r in 𝓝 0, U r) :
    ∀ᶠ m : ℕ in atTop, ∀ t : ℂ, modularValue den t P = J (principal m)+768 →
      t ≠ 0 ∧ U t⁻¹ ∧ B*(1+(m:ℝ))^k*‖t⁻¹‖ < 1 := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hU
  let D := max (max 1 r⁻¹) (max B (coeffSize P))
  have hd : 1 ≤ D := (le_max_left ..).trans (le_max_left ..)
  let d := P.natDegree+1
  filter_upwards [principal_large 768 ((D*2^k)^d) (k*d),eventually_ge_atTop 1] with m hm h₁
  intro t ht
  let A := D*(1+(m:ℝ))^k
  have ha : D ≤ A := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have hs : A < ‖t‖ := by
    by_contra! hs
    have he := modular_size (P:=P) hden (hd.trans ha) (((le_max_right ..).trans (le_max_right ..)).trans ha) hs
    rw [ht] at he
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast h₁
    have hh : A ≤ D*(2*(m:ℝ))^k := by unfold A;gcongr;linarith
    have hg := he.trans (pow_le_pow_left₀ (by positivity) hh d)
    rw [mul_pow (2:ℝ),←mul_assoc,mul_pow,←pow_mul] at hg
    exact hm.not_ge hg
  have hp := zero_lt_one.trans_le (hd.trans ha)
  have hpos := hp.trans hs
  refine ⟨norm_pos_iff.mp hpos,h ?_,?_⟩
  · rw [dist_zero_right,norm_inv,inv_lt_comm₀ hpos hr]
    exact (((le_max_right ..).trans (le_max_left ..)).trans ha).trans_lt hs
  rw [norm_inv,←div_eq_mul_inv,div_lt_one hpos]
  exact (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) (by positivity)).trans_lt hs

end
end ZilberPink.IncidenceCount

/-!
# Arithmetic bounds for different pole orders

The CM coordinate is evaluated using its own denominator. For the
remaining pair we take a common denominator, so the bound for the
least determinant applies even when the degrees are different.
-/

namespace ZilberPink.IncidenceCount

open Legendre CM Delta ModularValuation Polynomial Filter
open scoped Topology
noncomputable section

variable {den : ℤ} {d : ℕ}

private theorem pair_denominator (hden : den ≠ 0) (P Q : WeightedPoly d) :
    ∃ e : ℤ, e ≠ 0 ∧ ∃ X Y : Polynomial ℤ,
      (∀ t, modularValue e t X = P.value den t) ∧ (∀ t, modularValue e t Y = Q.value den t) := by
  have h (R : WeightedPoly d) (m : ℕ) (t : ℂ) :
      modularValue (den^R.m*den^m) t (R.p * Polynomial.C (den^m)) = R.value den t := by
    simp only [WeightedPoly.value,modularValue,map_mul,aeval_C,Int.cast_mul]
    exact mul_div_mul_right _ _ (Int.cast_ne_zero.mpr (pow_ne_zero _ hden))
  refine ⟨_,mul_ne_zero (pow_ne_zero P.m hden) (pow_ne_zero Q.m hden),_,
    Q.p * Polynomial.C (den^P.m),h P Q.m,?_⟩
  rw [mul_comm (den^P.m)]
  exact h Q P.m

/-- For an integral parameter, its degree and a bound on the absolute
values of its conjugates control the least determinant. -/
theorem integral_weighted_index (hden : den ≠ 0) (P Q : WeightedPoly d) :
    ∃ (C : ℝ) (j : ℕ), 0 < C ∧ ∀ {t : ℂ} {N : ℕ} {B : ℝ},
      IsIntegral ℤ t → 2 ≤ B → (∀ σ : ℂ ≃+* ℂ, ‖σ t‖ ≤ B) → 0 < N →
      Correspondence N (P.value den t) (Q.value den t) →
      (∀ M : ℕ, 0 < M → Correspondence M (P.value den t) (Q.value den t) → N ≤ M) →
      (N:ℝ) ≤ C*((minpoly ℚ t).natDegree*(2+Real.log B))^j := by
  obtain ⟨e,he,X,Y,hx,hy⟩ := pair_denominator hden P Q
  obtain ⟨C,j,hC,h⟩ := integral_poly_index_le he (max X.natDegree Y.natDegree)
  let A := max 1 (max (coeffSize X) (coeffSize Y))
  have hA : 1 ≤ A := le_max_left ..
  have ha := Real.log_nonneg hA
  refine ⟨C*(1+Real.log A)^j,j,by positivity,?_⟩
  intro t N B ht hB hg hN hn hm
  have hAB : A ≤ A*B := le_mul_of_one_le_right (by positivity) (by linarith)
  have hBA : B ≤ A*B := le_mul_of_one_le_left (by positivity) hA
  have hp := h (P:=X) (Q:=Y) (le_max_left ..) (le_max_right ..) ht (hB.trans hBA)
    (((le_max_left ..).trans (le_max_right ..)).trans hAB)
    (((le_max_right ..).trans (le_max_right ..)).trans hAB) (fun σ => (hg σ).trans hBA) hN
    (by rwa [hx,hy]) (by rwa [hx,hy])
  refine hp.trans ?_
  have hb := Real.log_nonneg (by linarith : 1 ≤ B)
  rw [Real.log_mul (by positivity) (by positivity),mul_assoc,←mul_pow,mul_left_comm (1+Real.log A)]
  gcongr
  nlinarith only [ha,mul_nonneg ha hb]

/-- Polynomial bound in the CM discriminant for a least match in two
other coordinates. The three degrees may differ. -/
theorem cm_weighted_index (hden : den ≠ 0) (P Q R : WeightedPoly d) :
    ∃ C : ℝ, ∃ k : ℕ, 0 < C ∧ ∀ {x t : ℂ} {N : ℕ},
      x ∈ exceptional → P.value den t = jInvariant x → 0 < N →
      Correspondence N (Q.value den t) (R.value den t) →
      (∀ M, 0 < M → Correspondence M (Q.value den t) (R.value den t) → N ≤ M) →
      (N:ℝ) ≤ C*(1+(discIndex x:ℝ))^k := by
  obtain ⟨e,he,X,Y,hx,hy⟩ := pair_denominator hden Q R
  have h := cm_poly_pair_index (pow_ne_zero P.m hden) he P.monic P.degree_pos X Y
  simp only [hx,hy] at h
  exact h

/-- It suffices to rule out polynomially bounded matches over large
principal CM values. -/
theorem finite_weighted_mixed_of_principal (hden : den ≠ 0) (P Q R : WeightedPoly d)
    (h : ∀ (C : ℝ), 0 < C → ∀ k : ℕ, ∀ᶠ m : ℕ in atTop, principal m ∈ Points m →
      ∀ t : ℂ, P.value den t = J (principal m)+768 → ∀ N : ℕ, 0 < N →
      (N:ℝ) ≤ C*(1+(m:ℝ))^k → ¬Correspondence N (Q.value den t) (R.value den t)) :
    {t : ℂ | P.value den t ∈ Andre.singular ∧ relatedJ (Q.value den t) (R.value den t)}.Finite := by
  classical
  obtain ⟨C,k,hC,hi⟩ := cm_weighted_index hden P Q R
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h C hC k)
  apply (finite_poly_index (pow_ne_zero P.m hden) P.monic P.degree_pos M).subset
  rintro t ⟨he,hm⟩
  rw [Andre.singular_eq] at he
  obtain ⟨x,hx,ht⟩ := he
  refine ⟨x,hx,le_of_lt (lt_of_not_ge ?_),ht.symm⟩
  intro hle
  let m := discIndex x
  have hp := principal_mem_primitivePoints (primitivePoints_subset _ (mem_discIndex hx).2)
  obtain ⟨σ,hσ⟩ := exists_conjugate_value hx hp
  have he : P.value den (σ t) = J (principal m)+768 := by rw [←weighted_aut,←ht,map_jInvariant,hσ]
  obtain ⟨hn,hf⟩ := Nat.find_spec hm
  have hh := hi hx ht.symm hn hf (fun _ h h' => Nat.find_min' hm ⟨h,h'⟩)
  have hv := hf.map hn σ
  rw [weighted_aut,weighted_aut] at hv
  exact hM m hle (primitivePoints_subset _ hp) (σ t) he _ hn hh hv

end
end ZilberPink.IncidenceCount

/-!
# CM coincidences over a polynomial parameter

Conjugate the CM value to the principal one. Above that value
the parameter grows faster than any power of the discriminant.
A sufficiently small match of the other two periods must fix
the principal period and contradicts the cusp displacement bound.
-/

namespace ZilberPink.IncidenceCount

open Legendre CM Delta ModularValuation Polynomial Filter
open scoped Topology
noncomputable section

variable {den : ℤ} {n : ℕ} {P Q R : WeightedPoly n}

private theorem norm_principal (m : ℕ) : ‖principal m‖ ≤ (m:ℝ)+1 := by
  have h := Complex.norm_le_abs_re_add_abs_im (principal m)
  rw [show (principal m).re = (↑(m%2):ℝ)/2 by simp [CM.principal],
    show (principal m).im = Real.sqrt m/2 by simp [CM.principal],
    abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)] at h
  have hp : (↑(m%2):ℝ) ≤ 1 := by exact_mod_cast (show m%2 ≤ 1 by omega)
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) m)]

private theorem shift_of_nome {z w : ℂ} (h : Node.q z = Node.q w) :
    ∃ j : ℤ, z = w+j := by
  rw [Node.q_exp,Node.q_exp] at h
  obtain ⟨j,hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨j,mul_left_cancel₀ Node.κ_ne ?_⟩
  rw [hj]
  unfold Node.κ
  ring

private theorem exclude_weighted_principal (hden : den ≠ 0) (a : P ≠ Q) (b : P ≠ R)
    (c : Q ≠ R) (V : ℝ) (hV : 0 < V) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, principal m ∈ Points m → ∀ t : ℂ, P.value den t = J (principal m)+768 →
      ∀ N : ℕ, 0 < N → (N:ℝ) ≤ V*(1+(m:ℝ))^k → ¬Correspondence N (Q.value den t) (R.value den t) := by
  obtain ⟨u,hu,hu₀,hJ⟩ := Node.rational_cusp
  obtain ⟨B,hB⟩ := normalized_jet hden hu hu₀ P
  obtain ⟨F,hF⟩ := normalized_jet hden hu hu₀ Q
  obtain ⟨G,hG⟩ := normalized_jet hden hu hu₀ R
  let C := (P.m:ℝ)*P.m*(Q.m*R.m*V)
  have hC : 0 < C := by
    unfold C
    exact mul_pos (mul_pos (Nat.cast_pos.mpr P.pos) (Nat.cast_pos.mpr P.pos))
      (mul_pos (mul_pos (Nat.cast_pos.mpr Q.pos) (Nat.cast_pos.mpr R.pos)) hV)
  let f := fun r => ((P.m:ℂ)*(F r-B r))/Node.κ
  let g := fun r => ((P.m:ℂ)*(G r-B r))/Node.κ
  have hf : AnalyticAt ℂ f 0 := (analyticAt_const.mul (hF.rational.sub hB.rational).analytic).div_const
  have hg : AnalyticAt ℂ g 0 := (analyticAt_const.mul (hG.rational.sub hB.rational).analytic).div_const
  obtain ⟨K,hK,hg'⟩ := weighted_period_gap P.pos hB hB hF hG hJ a b c
  obtain ⟨L,hL⟩ := hB.high hJ hu.analytic hu₀
  let D := ‖f 0‖+‖g 0‖+1
  have hD : 0 < D := by unfold D;positivity
  have hfg : ∀ᶠ r in 𝓝 (0:ℂ), ‖f r‖ + ‖g r‖ < D :=
    (hf.continuousAt.norm.add hg.continuousAt.norm).tendsto.eventually
      (gt_mem_nhds (lt_add_one _))
  have h₀ := principal_poly (pow_ne_zero P.m hden) P.p (2*D) 0 (hL.and hfg)
  have h₁ := principal_poly (pow_ne_zero P.m hden) P.p (100*C*3^4*D) (k+4) ((hF.period hJ 1).and (hG.period hJ 1))
  have h₂ := principal_poly (pow_ne_zero P.m hden) P.p (K*C^2) (k*2) hg'
  filter_upwards [h₀,h₁,h₂,(tendsto_comap_iff.mp tendsto_principal_cusp).eventually (eventually_ge_atTop (max K L))]
      with m h₀ h₁ h₂ hi
  intro hp t ht N hN hM he
  let s := t⁻¹
  let z := principal m
  obtain ⟨ht₀,⟨hl,hfg⟩,hd⟩ := h₀ t ht
  obtain ⟨_,⟨hw,hv⟩,hsmall⟩ := h₁ t ht
  obtain ⟨_,hgap,hgap'⟩ := h₂ t ht
  have hs := inv_ne_zero ht₀
  have hi' : K ≤ z.im := (le_max_left ..).trans hi
  have hz : Node.q z = (polyNome den n B s)^P.m :=
    hl hs z ((le_max_right ..).trans hi) (by simpa only [inv_inv] using ht.symm)
  obtain ⟨y,hy⟩ := exists_poly_period hden n B hs
  obtain ⟨j,hj⟩ := shift_of_nome (z:=z) (w:=(P.m:ℂ)*y) (by rw [nome_scale,hy];exact hz)
  let W := y+s*((F s-B s)/Node.κ)
  let U := y+s*((G s-B s)/Node.κ)
  obtain ⟨hw,ew⟩ := hw hs W (poly_period_translate F hy)
  obtain ⟨hv,ev⟩ := hv hs U (poly_period_translate G hy)
  rw [inv_inv] at ew ev
  have hW := zero_lt_one.trans_le hw
  have hU := zero_lt_one.trans_le hv
  have he' := normalize_match Q.pos R.pos hN hW hU (by rw [ew,ev];exact he)
  have hn := Nat.mul_pos (Nat.mul_pos Q.pos R.pos) hN
  have hm' := linked P.pos P.pos hn (scale_match hW P.m j) (scale_match hU P.m j) he'
  let w := z+s*f s
  let v := z+s*g s
  have ew' : w = P.m*W+j := by unfold w W f;rw [hj];ring
  have ev' : v = P.m*U+j := by unfold v U g;rw [hj];ring
  have hspos (x : ℂ) (hx : 0 < x.im) : 0 < ((P.m:ℂ)*x+j).im := by
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr P.pos : (0:ℝ) < P.m) hx
  rw [←ew',←ev'] at hm'
  let M := P.m*P.m*(Q.m*R.m*N)
  have hm : 0 < M := Nat.mul_pos (Nat.mul_pos P.pos P.pos) hn
  have hM' : (M:ℝ) ≤ C*(1+(m:ℝ))^k := by
    unfold M C
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,mul_assoc ((P.m:ℝ)*P.m),mul_assoc ((Q.m:ℝ)*R.m)]
    gcongr
  obtain ⟨A,hA,he⟩ := (correspondence_iff_frac hm (ew'.symm ▸ hspos W hW) (ev'.symm ▸ hspos U hU)).mp hm'
  have hpos : 0 < A.det := by omega
  let δ := D*‖s‖
  have hs₁ : δ ≤ 1/2 := by
    rw [pow_zero,mul_one] at hd
    unfold δ s
    linarith
  have hd' {x : ℂ} (hx : ‖x‖ ≤ D) : ‖z+s*x-z‖ ≤ δ := by
    rw [add_sub_cancel_left,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hw' : ‖w-z‖ ≤ δ := hd' ((le_add_of_nonneg_right (norm_nonneg _)).trans hfg.le)
  have hv' : ‖v-z‖ ≤ δ := hd' ((le_add_of_nonneg_left (norm_nonneg _)).trans hfg.le)
  have hsm : 100*(A.det:ℝ)*((m:ℝ)+1+2)^4*δ < 1 := by
    rw [hA,Int.cast_natCast]
    calc
      _ ≤ 100*(C*(1+(m:ℝ))^k)*(3*(1+(m:ℝ)))^4*δ := by
        have hδ : 0 ≤ δ := by unfold δ;positivity
        gcongr
        linarith [Nat.cast_nonneg (α:=ℝ) m]
      _ = (100*C*3^4*D)*(1+(m:ℝ))^(k+4)*‖s‖ := by unfold δ;rw [mul_pow,pow_add];ring
      _ < 1 := hsmall
  obtain ⟨j,p,_,_,heq⟩ := principal_coeffs hp
  have hq : z^2+((-p:ℤ):ℂ)*z+((j:ℤ):ℂ)=0 := by
    change z^2 = _*z-_ at heq
    rw [heq,Int.cast_neg,Int.cast_natCast];ring
  have he' := fixes_near_quadratic hq (hK.trans hi') hpos he
    (by simp : 1 ≤ (m:ℝ)+1) (norm_principal m) hw' hv' hs₁ hsm
  have h := hgap hs z hi' A A hpos hpos (Or.inr rfl) (by simpa using he') he
  rw [max_self,hA,Int.cast_natCast] at h
  rw [pow_mul,mul_assoc K,←mul_pow] at hgap'
  exact hgap'.not_ge (h.trans (by gcongr))

/-- Three distinct coordinates, with possibly different pole orders,
admit only finitely many parameters with one CM value and a modular
match between the other two. -/
theorem finite_weighted_mixed (hden : den ≠ 0) (a : P ≠ Q) (b : P ≠ R) (c : Q ≠ R) :
    {t : ℂ | P.value den t ∈ Andre.singular ∧ relatedJ (Q.value den t) (R.value den t)}.Finite :=
  finite_weighted_mixed_of_principal hden P Q R (exclude_weighted_principal hden a b c)

end
end ZilberPink.IncidenceCount
