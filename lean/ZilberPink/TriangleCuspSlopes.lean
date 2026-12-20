import ZilberPink.TriangleCuspFace

/-!
# Finitely many relative translations and slopes

When both denominators are large, all monomials of maximal weight
have the same first exponent. Two of them determine the slope. Their
face polynomial is nonzero and determines the phase up to finite choice.
-/

namespace ZilberPink.Legendre.TriangleCusp

open Set
noncomputable section

private theorem exists_two {P : Pol} {E : Finset Index} (he : E ⊆ P.support) (hn : E.Nonempty)
    {b : ℚ} (h : (face P E).eval (phase b) = 0) : ∃ i ∈ E, ∃ j ∈ E, i ≠ j := by
  obtain ⟨i,hi⟩ := hn
  refine ⟨i,hi,?_⟩
  by_contra! hh
  have heq : E = {i} := Finset.Subset.antisymm (fun j hj => Finset.mem_singleton.mpr (hh _ hj).symm)
    (Finset.singleton_subset_iff.mpr hi)
  rw [face,heq,Finset.sum_singleton,Polynomial.eval_monomial] at h
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp (he hi)) (pow_ne_zero _ (phase_ne b)) h

def ratio (i j : Index) := ((j 1 : ℚ) - i 1) / ((i 2 : ℚ) - j 2)

private theorem slope_eq {S T : Sheet} {i j : Index} (h : i ≠ j)
    (hw : weight S T i = weight S T j) (hh : i 0 = j 0) : slope S T = ratio i j := by
  have h₂ : (i 2 : ℚ) - j 2 ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne (unequal_tail h hw hh))
  unfold weight at hw
  rw [hh,add_assoc,add_assoc] at hw
  have ht : (T.n : ℚ)*i 1 + S.n*i 2 = T.n*j 1 + S.n*j 2 := by exact_mod_cast add_left_cancel hw
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr T.pos.ne') h₂).mpr
  linear_combination ht

private theorem phase_eq {a b : ℚ} (h : phase a = phase b) : ∃ n : ℤ, a = b - n := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hp : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have he : (a : ℂ) = (b : ℂ) - n := mul_right_cancel₀ hp (by linear_combination -hn)
  exact ⟨n,by exact_mod_cast he⟩

private theorem finite_phase (c : ℚ) {D : Set ℂ} (hd : D.Finite) :
    {a : ℚ | -c ≤ a ∧ a ≤ 1 ∧ phase a ∈ D}.Finite := by
  let K := fun z => {a : ℚ | -c ≤ a ∧ a ≤ 1 ∧ phase a = z}
  have hk (z) : (K z).Finite := by
    rcases (K z).eq_empty_or_nonempty with he | ⟨b,_,_,hb⟩
    · rw [he]; exact finite_empty
    obtain ⟨m,hm⟩ := exists_int_lt (b-1)
    obtain ⟨n,hn⟩ := exists_int_gt (b+c)
    apply ((finite_Icc m n).image (fun t : ℤ => b - (t : ℚ))).subset
    rintro a ⟨h₁,h₂,h₃⟩
    obtain ⟨t,ht⟩ := phase_eq (h₃.trans hb.symm)
    have hl : (m : ℚ) ≤ t ∧ (t : ℚ) ≤ n := by constructor <;> linarith
    exact ⟨t,⟨by exact_mod_cast hl.1,by exact_mod_cast hl.2⟩,ht.symm⟩
  exact (hd.biUnion (fun z _ => hk z)).subset fun a ha => mem_iUnion₂.mpr ⟨_,ha.2.2,ha.1,ha.2.1,rfl⟩

private theorem shift_bound (S T : Sheet) : -slope S T ≤ shift S T ∧ shift S T ≤ 1 := by
  have hn : 0 < (T.n : ℚ) := Nat.cast_pos.mpr T.pos
  unfold slope shift
  rw [← neg_div,div_le_div_iff_of_pos_right hn,div_le_one hn]
  constructor
  · exact_mod_cast (show -(S.n : ℤ) ≤ T.a - S.a by have := S.hi; have := T.lo; omega)
  exact_mod_cast (show T.a - S.a ≤ (T.n : ℤ) by have := T.hi; have := S.lo; omega)

theorem finite_relative_sheets (P : Pol) (hp : P ≠ 0) :
    ∃ L : Set (ℚ × ℚ), L.Finite ∧ ∀ S T : Sheet, width P < S.n → width P < T.n →
      (∀ v ∈ lifts S.arg T.arg, MvPolynomial.eval v P = 0) → (slope S T,shift S T) ∈ L := by
  classical
  let U := P.support
  let C := (fun s : Index × Index => ratio s.1 s.2) '' ((U : Set Index) ×ˢ (U : Set Index))
  have hc : C.Finite := (U.finite_toSet.prod U.finite_toSet).image _
  let F := U.powerset.filter (fun E => face P E ≠ 0)
  let D := ⋃ E ∈ F, {z : ℂ | (face P E).eval z = 0}
  have hd : D.Finite := F.finite_toSet.biUnion fun E hE =>
    Polynomial.finite_setOf_isRoot (Finset.mem_filter.mp hE).2
  let L := ⋃ c ∈ C, (Prod.mk c) '' {a : ℚ | -c ≤ a ∧ a ≤ 1 ∧ phase a ∈ D}
  refine ⟨L,hc.biUnion (fun c _ => (finite_phase c hd).image _),fun S T hs ht h => ?_⟩
  obtain ⟨E,he,hn,hw,hr⟩ := exists_leading_face hp h
  have he' (i) (hi : i ∈ E) (j) (hj : j ∈ E) : i 0 = j 0 :=
    equal_head hs ht (he hi) (he hj) (hw i hi j hj)
  have hf : E ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr he,face_ne_zero he hn
    (fun i hi j hj h => unequal_tail h (hw i hi j hj) (he' i hi j hj))⟩
  obtain ⟨i,hi,j,hj,hij⟩ := exists_two he hn hr
  have hm : slope S T ∈ C := ⟨(i,j),⟨he hi,he hj⟩,(slope_eq hij (hw i hi j hj) (he' i hi j hj)).symm⟩
  exact mem_iUnion₂.mpr ⟨_,hm,shift S T,
    ⟨(shift_bound S T).1,(shift_bound S T).2,mem_iUnion₂.mpr ⟨E,hf,hr⟩⟩,rfl⟩

end
end ZilberPink.Legendre.TriangleCusp
