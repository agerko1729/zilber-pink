import ZilberPink.QTPoly
import ZilberPink.HeightDenominator

/-!
# A common number field for fixed algebraic data
-/

namespace ZilberPink.Separation

open MvPolynomial

theorem common_denominator {L : CoeffField} {I : Type} {s : Finset I} {x : I → ℂ} {B : ℕ}
    (h : ∀ i ∈ s, ∃ N : ℕ, 0 < N ∧ N ≤ 2^B ∧ Clear L N B (x i)) :
    ∃ N : ℕ, 0 < N ∧ N ≤ 2^(B*s.card) ∧ ∀ i ∈ s, Clear L N B (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by decide, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨N,hN,hn,hx⟩ := h i (Finset.mem_insert_self ..)
    obtain ⟨M,hM,hm,hy⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨M*N,by positivity,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hi,Nat.mul_succ,pow_add]
      exact Nat.mul_le_mul hm hn
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hx.of_dvd (dvd_mul_left ..)
    · exact (hy j hj).of_dvd (dvd_mul_right ..)

theorem clear_of_height {K : Type} [Field K] [NumberField K] {L : CoeffField}
    (φ : K →+* L) {x : K} {B : ℕ} (hx : Height.mulHeight₁ x ≤ (2 : ℝ)^B) :
    ∃ N : ℕ, 0 < N ∧ N ≤ 2^B ∧ Clear L N B (φ x : ℂ) := by
  obtain ⟨N,hN,hn,hi⟩ := ProjectiveHeight.exists_denominator x
  refine ⟨N,hN,by exact_mod_cast hn.trans hx,φ x,rfl,?_,fun σ =>
    (HeightBox.norm_embedding_le_mulHeight₁ (σ.comp φ) x).trans hx⟩
  simpa only [map_mul,map_natCast] using map_isIntegral_int φ hi

theorem clear_finite (s : Finset ℂ) (hs : ∀ x ∈ s, IsAlgebraic ℚ x) :
    ∃ (L : CoeffField) (_ : NumberField L) (N B : ℕ),
      0 < N ∧ N ≤ 2^B ∧ ∀ x ∈ s, Clear L N B x := by
  classical
  let L := IntermediateField.adjoin ℚ (s : Set ℂ)
  have : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => (hs x hx).isIntegral)
  have : NumberField L := NumberField.of_module_finite ℚ L
  let x : s → L := fun i => ⟨i.val,IntermediateField.subset_adjoin ℚ _ i.property⟩
  obtain ⟨C,hC⟩ := Finite.exists_le (fun i => Height.mulHeight₁ (x i))
  obtain ⟨B,hB⟩ := exists_nat_gt C
  have hb : (B : ℝ) ≤ 2^B := by exact_mod_cast (Nat.lt_two_pow_self (n := B)).le
  obtain ⟨N,hN,hn,h⟩ := common_denominator (s := Finset.univ) (x := fun i : s => i.val)
    (fun i _ => clear_of_height (RingHom.id L) ((hC i).trans (hB.le.trans hb)))
  refine ⟨L,inferInstance,N,max (B*(Finset.univ : Finset s).card) B,hN,
    hn.trans (Nat.pow_le_pow_right (by decide) (le_max_left ..)),?_⟩
  exact fun y hy => (h ⟨y,hy⟩ (Finset.mem_univ _)).mono (le_max_right ..)

theorem clear_vector_field {d : ℕ} (A : Fin d → MvPolynomial (Fin d) ℂ) (x : Fin d → ℂ)
    (hA : ∀ i e, IsAlgebraic ℚ ((A i).coeff e)) (hx : ∀ i, IsAlgebraic ℚ (x i)) :
    ∃ (L : CoeffField) (_ : NumberField L) (M B : ℕ), 0 < M ∧ M ≤ 2^B ∧
      (∀ i, Clear L M B (x i)) ∧ (∀ i, ClearPoly L M B (A i)) := by
  classical
  let s := Finset.univ.image x ∪ Finset.univ.biUnion (fun i => (A i).support.image (fun e => (A i).coeff e))
  have hs : ∀ z ∈ s, IsAlgebraic ℚ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hx i
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp h
    exact hA i e
  obtain ⟨L,hL,M,B,hM,hm,he⟩ := clear_finite s hs
  refine ⟨L,hL,M,B,hM,hm,fun i => he _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,by simp,rfl⟩)),?_⟩
  intro i e
  by_cases hj : e ∈ (A i).support
  · exact he _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i,by simp,Finset.mem_image.mpr ⟨e,hj,rfl⟩⟩))
  rw [notMem_support_iff.mp hj]
  exact Clear.zero ..

end ZilberPink.Separation
