import ZilberPink.CuspBranchesEquation
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.Polynomial.Eval.Subring

/-!
# Specializing finitely many complex coefficients while fixing all algebraic numbers
-/

namespace ZilberPink.Legendre.CuspGeneral

open CuspBalance AtInfinity Polynomial CuspBranches Set
noncomputable section

abbrev K := algebraicClosure ℚ ℂ

private theorem lift {k : Type} [Field k] [IsAlgClosed k] {B : Type} [CommRing B] [Nontrivial B] [Algebra k B]
    [Algebra.FiniteType k B] : Nonempty (B →ₐ[k] k) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal B
  letI := hm
  letI := Ideal.Quotient.field m
  have : Module.Finite k (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  exact ⟨(IsAlgClosed.lift : (B ⧸ m) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m)⟩

theorem specialize {S : Set ℂ} (hS : S.Finite) :
    ∃ B : Subalgebra K ℂ, S ⊆ B ∧ ∃ f : B →ₐ[K] ℂ, ∀ b, IsAlgebraic ℚ (f b) := by
  let B := Algebra.adjoin K S
  have : Algebra.FiniteType K B := Algebra.FiniteType.adjoin_of_finite hS
  have : IsAlgClosed K := (algebraicClosure.isAlgClosure ℚ ℂ).1
  obtain ⟨f⟩ := lift (k:=K) (B:=B)
  exact ⟨B,Algebra.subset_adjoin,(Algebra.ofId K ℂ).comp f,fun b =>
    mem_algebraicClosure_iff.mp (f b).property⟩

theorem normalized_axis {P : Polynomial ℂ} (h : Axis P) {x : ℂ} (hx : IsAlgebraic ℚ x) :
    IsAlgebraic ℚ (P.eval x / P.leadingCoeff) := by
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots,mul_div_cancel_left₀ _ (leadingCoeff_ne_zero.mpr h.1)]
  apply mem_algebraicClosure_iff.mp
  apply K.toSubalgebra.multiset_prod_mem
  intro a ha
  obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := h.2 _ ((mem_roots h.1).mp ht)
  exact K.sub_mem (mem_algebraicClosure_iff.mpr hx) (mem_algebraicClosure_iff.mpr (exceptional_j_algebraic hy))

theorem map_value {B : Type} [CommRing B] (f : B →+* ℂ) (S : Polynomial (Polynomial B)) (x y : B) :
    f (S.eval₂ (evalRingHom y) x) = value (S.map (mapRingHom f)) (f x) (f y) := by
  rw [value,eval₂_map,hom_eval₂]
  congr 1
  apply RingHom.ext
  intro p
  change f (p.eval y) = (p.map f).eval (f y)
  rw [eval_map,eval₂_at_apply]

def rescale (a : ℂ) (R : Bivar) : Bivar := C (C a) * R

theorem coeff_rescale (a : ℂ) (R : Bivar) (i j : ℕ) :
    ((rescale a R).coeff i).coeff j = a*(R.coeff i).coeff j := by
  rw [rescale,coeff_C_mul,coeff_C_mul]

theorem value_rescale (a : ℂ) (R : Bivar) (x y : ℂ) :
    value (rescale a R) x y = a*value R x y := by
  simp [value,rescale]

theorem specialize_coefficients {I : Type} [Finite I] (u : I → ℂ) (hu : ∀ i, u i ≠ 0) (R : Bivar) :
    ∃ (B : Subalgebra K ℂ) (f : B →ₐ[K] ℂ) (v : I → B) (S : Polynomial (Polynomial B)),
      (∀ i, (v i:ℂ) = u i ∧ f (v i) ≠ 0 ∧ IsAlgebraic ℚ (f (v i))) ∧
      S.map (mapRingHom B.val.toRingHom) = R := by
  let a := fun t : Fin (R.natDegree+1) × Fin (innerDegree R+1) => (R.coeff t.1.val).coeff t.2.val
  obtain ⟨B,hB,f,hf⟩ := specialize (((finite_range u).union (finite_range fun i => (u i)⁻¹)).union (finite_range a))
  let v (i : I) : B := ⟨u i,hB (.inl (.inl ⟨i,rfl⟩))⟩
  let w (i : I) : B := ⟨(u i)⁻¹,hB (.inl (.inr ⟨i,rfl⟩))⟩
  have hn (i : I) : f (v i) ≠ 0 := by
    have he : v i*w i = 1 := Subtype.ext (mul_inv_cancel₀ (hu i))
    exact left_ne_zero_of_mul (by rw [← map_mul,he,map_one]; exact one_ne_zero : f (v i)*f (w i) ≠ 0)
  have hd : R ∈ (mapRingHom (mapRingHom B.val.toRingHom)).rangeS := by
    apply (mem_map_rangeS _).mpr
    intro i
    apply (mem_map_rangeS _).mpr
    intro j
    by_cases hz : (R.coeff i).coeff j = 0
    · rw [hz]; exact ⟨0,rfl⟩
    have hi := le_natDegree_of_ne_zero (show R.coeff i ≠ 0 by intro ht; simp [ht] at hz)
    have hj := (le_natDegree_of_ne_zero hz).trans (degree_le_inner R i)
    exact ⟨⟨_,hB (.inr ⟨(⟨i,by omega⟩,⟨j,by omega⟩),rfl⟩)⟩,rfl⟩
  obtain ⟨S,hS⟩ := hd
  exact ⟨B,f,v,S,fun i => ⟨rfl,hn i,hf _⟩,hS⟩

end
end ZilberPink.Legendre.CuspGeneral
