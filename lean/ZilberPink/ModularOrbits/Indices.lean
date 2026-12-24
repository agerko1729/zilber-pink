import ZilberPink.FilteredLie.Counting
import ZilberPink.HeckeDegreePoint
import ZilberPink.IsogenyHeightIndex
import ZilberPink.ModularOrbits.FieldOrbits
import ZilberPink.NodeHeckeRelation

/-! # The determinant index along a chain of matches -/

namespace ZilberPink.Legendre.IsogenyHeight
open CM
noncomputable section

theorem matchIndex_symm (x y : ℂ) : matchIndex x y = matchIndex y x := by
  unfold matchIndex
  congr 1
  ext n
  exact and_congr_right fun hn => ⟨Node.correspondence_symm hn,Node.correspondence_symm hn⟩

private theorem compose {m n : ℕ} (hm : 0 < m) {x y z : ℂ}
    (h : Correspondence m x y) (h' : Correspondence n y z) : Correspondence (m*n) x z := by
  obtain ⟨u,hu,hx,A,hA,hy⟩ := h
  obtain ⟨v,hv,hy',B,hB,hz⟩ := h'
  have ha : 0 < A.det := by rw [hA]; exact_mod_cast hm
  obtain ⟨g,hg⟩ := (Delta.J_eq_iff hv (frac_pos ha hu)).mp (add_right_cancel (hy'.trans hy.symm))
  have hpos : 0 < (g : MatZ).det := by rw [g.property]; exact zero_lt_one
  refine ⟨u,hu,hx,B*(g:MatZ)*A,?_,?_⟩
  · rw [Matrix.det_mul,Matrix.det_mul,hA,hB,g.property,mul_one,Nat.cast_mul,mul_comm]
  rw [frac_mul _ ha hu,frac_mul _ hpos (frac_pos ha hu),hg]
  exact hz

private theorem spec {x y : ℂ} (h : 0 < matchIndex x y) :
    Correspondence (matchIndex x y) (jInvariant x) (jInvariant y) := by
  let S := {n | 0 < n ∧ Correspondence n (jInvariant x) (jInvariant y)}
  have hs : S.Nonempty := by
    by_contra hh
    change 0 < sInf S at h
    rw [Set.not_nonempty_iff_eq_empty.mp hh] at h
    simp at h
  exact (Nat.sInf_mem hs).2

theorem index_product {x y z : ℂ} (h : 0 < matchIndex x y) (h' : 0 < matchIndex y z) :
    0 < matchIndex x z ∧ matchIndex x z ≤ matchIndex x y * matchIndex y z := by
  have ht : matchIndex x y * matchIndex y z ∈
      {n | 0 < n ∧ Correspondence n (jInvariant x) (jInvariant z)} :=
    ⟨mul_pos h h',compose h (spec h) (spec h')⟩
  exact ⟨(Nat.sInf_mem (Set.nonempty_of_mem ht)).1,Nat.sInf_le ht⟩

theorem anchored_index {x y a b : ℂ} (h : 0 < matchIndex a x) (h' : 0 < matchIndex b y) :
    matchIndex x y ≤ matchIndex a x * matchIndex a b * matchIndex b y := by
  by_cases ht : 0 < matchIndex x y
  · have hba : 0 < matchIndex y b := (matchIndex_symm b y) ▸ h'
    have hab := (index_product (index_product h ht).1 hba).1
    rw [matchIndex_symm a x] at h ⊢
    have hx := index_product h hab
    exact (index_product hx.1 h').2.trans (Nat.mul_le_mul_right _ hx.2)
  omega

end
end ZilberPink.Legendre.IsogenyHeight

/-!
## The Hecke index over a transcendental invariant

Clear the coefficients of a minimal polynomial over the field generated
by the first invariant. The degree in the second invariant does not
increase, so the degree bound on the Hecke sheet applies.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Set Coordinates ConjugateCount IntermediateField MvPolynomial
noncomputable section

variable {x y : ℂ} {K : IntermediateField ℚ ℂ}

theorem finite_orbit_of_match (hx : x ∉ twice) (hy : y ∉ twice) (hm : PeriodMatch x y)
    (hK : jInvariant x ∈ K) : (scalarOrbit K y).Finite := by
  classical
  obtain ⟨hN,z,hz,he,A,hA,hv⟩ := matchIndex_spec hx hy hm
  let F := CM.heckeValues (matchIndex x y) z
  have h := (CM.mem_heckeValues hN hz).mpr ⟨A,hA,rfl⟩
  refine (F.toFinset.finite_toSet.biUnion fun a _ => finite_jInvariant_fiber (a+768)).subset ?_
  rintro _ ⟨σ,hσ,rfl⟩
  have hfix : σ (Delta.J z) = Delta.J z := by
    have hh := hσ _ hK
    rw [←he,map_add,map_ofNat] at hh
    exact add_right_cancel hh
  have hmem : σ (Delta.J (CM.frac A z)) ∈ F := by
    rw [show F = F.map σ from (CM.map_heckeValues hN hz hz hfix).symm]
    exact Multiset.mem_map.mpr ⟨_,h,rfl⟩
  have hy' : y ≠ 0 ∧ y ≠ 1 := by simpa [twice] using hy
  refine mem_iUnion₂.mpr ⟨_,Multiset.mem_toFinset.mpr hmem,by simpa using hy'.1,by simpa using hy'.2,?_⟩
  rw [←map_jInvariant,←hv,map_add,map_ofNat]

theorem algebraic_of_match (hx : x ∉ twice) (hy : y ∉ twice) (hm : PeriodMatch x y)
    (hK : jInvariant x ∈ K) : IsAlgebraic K y :=
  algebraic_of_countable_relative_orbit K (finite_orbit_of_match hx hy hm hK).countable

private theorem card_scalarOrbit (h : IsAlgebraic K y) :
    (scalarOrbit K y).ncard = (minpoly K y).natDegree := by
  let f := fun z : ℂ => fun _ : Fin 1 => z
  have hi : Function.Injective f := fun _ _ he => congrFun he 0
  have he : relativeOrbit K (f y) = f '' scalarOrbit K y := by
    ext v
    constructor
    · rintro ⟨σ,hσ,rfl⟩
      exact ⟨σ y,⟨σ,hσ,rfl⟩,rfl⟩
    rintro ⟨_,⟨σ,hσ,rfl⟩,rfl⟩
    exact ⟨σ,hσ,rfl⟩
  rw [←hi.injOn.ncard_image,←he,ncard_relativeOrbit (fun _ => h),relativeDegree,
    show range (f y) = {y} from range_const,adjoin.finrank h.isIntegral]

private theorem clear_coefficients (a : ℂ) (p : Polynomial (adjoin ℚ {a})) :
    ∃ d : ℂ, d ≠ 0 ∧ ∃ T : ℕ → Polynomial ℚ, ∀ i ≤ p.natDegree,
      Polynomial.aeval a (T i) = d * (p.coeff i : ℂ) := by
  have h (i : ℕ) : ∃ r s : Polynomial ℚ, Polynomial.aeval a s ≠ 0 ∧
      Polynomial.aeval a r = Polynomial.aeval a s * (p.coeff i : ℂ) := by
    obtain ⟨r,s,he⟩ := (mem_adjoin_simple_iff ℚ _).mp (p.coeff i).property
    by_cases hn : Polynomial.aeval a s = 0
    · exact ⟨0,1,by simp,by simp [he,hn]⟩
    exact ⟨r,s,hn,by rw [he,mul_div_cancel₀ _ hn]⟩
  choose r s hn he using h
  let U := Finset.range (p.natDegree + 1)
  refine ⟨∏ i ∈ U, Polynomial.aeval a (s i),Finset.prod_ne_zero_iff.mpr (fun i _ => hn i),
    fun i => (∏ j ∈ U.erase i, s j) * r i,fun i hi => ?_⟩
  have ht : i ∈ U := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  rw [map_mul,map_prod,he,←mul_assoc,Finset.prod_erase_mul _ _ ht]

private theorem clear_equation (a : ℂ) (p : Polynomial (adjoin ℚ {a})) (hp : p ≠ 0) :
    ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧ P.degreeOf 1 ≤ p.natDegree ∧
      (∀ e, IsAlgebraic ℚ (P.coeff e)) ∧ ∀ b : ℂ, Polynomial.aeval b p = 0 → eval ![a,b] P = 0 := by
  obtain ⟨d,hd,T,hT⟩ := clear_coefficients a p
  let U := Finset.range (p.natDegree + 1)
  let f := algebraMap ℚ ℂ
  let Q : MvPolynomial (Fin 2) ℚ :=
    ∑ i ∈ U, ∑ j ∈ Finset.range ((T i).natDegree+1), C ((T i).coeff j) * X 0 ^ j * X 1 ^ i
  let P := map f Q
  have hP : P = ∑ i ∈ U, ∑ j ∈ Finset.range ((T i).natDegree+1),
      C (f ((T i).coeff j)) * X 0 ^ j * X 1 ^ i := by simp [P,Q]
  have he (b : ℂ) : eval ![a,b] P = d * Polynomial.aeval b p := by
    rw [hP,Polynomial.aeval_def,Polynomial.eval₂_eq_sum_range,Finset.mul_sum,map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [map_sum,map_mul,map_pow,eval_C,eval_X,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [←Finset.sum_mul,←Polynomial.eval₂_eq_sum_range,←Polynomial.aeval_def,
      hT i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),mul_assoc]
    rfl
  refine ⟨P,?_,?_,?_,fun b h => by rw [he,h,mul_zero]⟩
  · intro hn
    apply hp
    apply Polynomial.funext
    intro b
    have hh := he (b : ℂ)
    rw [hn,map_zero] at hh
    have hz := (mul_eq_zero.mp hh.symm).resolve_left hd
    change Polynomial.eval₂ (algebraMap (adjoin ℚ {a}) ℂ) (algebraMap (adjoin ℚ {a}) ℂ b) p = 0 at hz
    simpa only [Polynomial.eval₂_at_apply,map_eq_zero,Polynomial.eval_zero] using hz
  · rw [hP]
    refine (degreeOf_sum_le ..).trans (Finset.sup_le fun i hi => ?_)
    refine (degreeOf_sum_le ..).trans (Finset.sup_le fun j _ => ?_)
    refine (degreeOf_mul_le ..).trans ((add_le_add (degreeOf_mul_le ..) (degreeOf_pow_le ..)).trans ?_)
    have hz := degreeOf_pow_le (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) ℂ) j
    rw [degreeOf_X_of_ne (by decide : (1 : Fin 2) ≠ 0),mul_zero] at hz
    rw [degreeOf_C,degreeOf_X_self,Nat.eq_zero_of_le_zero hz,add_zero,zero_add,mul_one]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  intro e
  rw [show P = map f Q from rfl,coeff_map]
  exact isAlgebraic_algebraMap _

theorem matchIndex_le_orbit (hx : x ∉ twice) (hy : y ∉ twice) (hm : PeriodMatch x y)
    (ht : ¬ IsAlgebraic ℚ x) :
    matchIndex x y ≤ (scalarOrbit (adjoin ℚ {jInvariant x}) y).ncard := by
  let K := adjoin ℚ {jInvariant x}
  have hf : (scalarOrbit K y).Finite := finite_orbit_of_match hx hy hm (subset_adjoin ℚ _ rfl)
  have hs : scalarOrbit K (jInvariant y) ⊆ jInvariant '' scalarOrbit K y := by
    rintro _ ⟨σ,hσ,rfl⟩
    exact ⟨σ y,⟨σ,hσ,rfl⟩,(map_jInvariant σ y).symm⟩
  have ha := algebraic_of_countable_relative_orbit K ((hf.image _).subset hs).countable
  obtain ⟨P,hp,hd,hc,he⟩ := clear_equation _ (minpoly K (jInvariant y)) (minpoly.ne_zero ha.isIntegral)
  have h := (matchIndex_le_degree (.inl ht) hp hc (he _ (minpoly.aeval K (jInvariant y)))).trans hd
  rw [←card_scalarOrbit ha] at h
  exact h.trans ((ncard_le_ncard hs (hf.image _)).trans (ncard_image_le hf))

end
end ZilberPink.Legendre.IsogenyHeight
