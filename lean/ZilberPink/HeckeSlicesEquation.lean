import ZilberPink.HeckeExcessUniform

/-!
# Restricting a modular equation to prescribed parameter values
-/

namespace ZilberPink.Legendre.HeckeExcess

open Function Set Coordinates DisjointCusp TriangleCusp ModelObj Factors AffineLine MvPolynomial
noncomputable section
variable {k : ℕ} (S : Set (Fin k))

def places : Fin (Nat.card S) → Fin k := Subtype.val ∘ (Finite.equivFin S).symm

theorem places_injective : Injective (places S) := Subtype.val_injective.comp (Finite.equivFin S).symm.injective

theorem places_mem (i : Fin (Nat.card S)) : places S i ∈ S := ((Finite.equivFin S).symm i).property

private def subst (u : Vec k) (i : Fin k) : PrimeChart.Pol (Nat.card S) := by
  classical
  exact if h : i ∈ S then X (Finite.equivFin S ⟨i,h⟩) else C (u i)

def slice (u : Vec k) (p : PrimeChart.Pol k) : PrimeChart.Pol (Nat.card S) := aeval (subst S u) p

theorem degree_slice (u : Vec k) (p : PrimeChart.Pol k) : (slice S u p).totalDegree ≤ p.totalDegree := by
  classical
  have hs (i) : (subst S u i).totalDegree ≤ 1 := by
    unfold subst
    split
    · exact (totalDegree_X _).le
    exact (totalDegree_C _).le.trans (Nat.zero_le _)
  unfold slice
  conv_lhs => rw [p.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq,totalDegree_C,zero_add,Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum ?_).trans (le_totalDegree hm))
  intro i _
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hs i))

open Classical in
theorem eval_slice (u v : Vec k) (p : PrimeChart.Pol k) :
    eval (v ∘ places S) (slice S u p) = eval (S.piecewise v u) p := by
  change aeval _ (bind₁ _ p) = aeval (S.piecewise v u) p
  rw [aeval_bind₁]
  have he : (fun i => aeval (v ∘ places S) (subst S u i)) = S.piecewise v u := by
    funext i
    by_cases h : i ∈ S
    · rw [subst,dif_pos h,Set.piecewise_eq_of_mem _ _ _ h]
      exact (aeval_X _ _).trans (congrArg (v ∘ Subtype.val) ((Finite.equivFin S).symm_apply_apply ⟨i,h⟩))
    rw [subst,dif_neg h,Set.piecewise_eq_of_notMem _ _ _ h]
    exact aeval_C _ _
  rw [he]

theorem eval_slice_of_agree (u v : Vec k) (p : PrimeChart.Pol k) (h : ∀ i ∉ S, u i = v i) :
    eval (v ∘ places S) (slice S u p) = eval v p := by
  classical
  have he : S.piecewise v u = v := by
    funext i
    by_cases hi : i ∈ S
    · simp [Set.piecewise,hi]
    simp [Set.piecewise,hi,h i hi]
  rw [eval_slice,he]

theorem slice_bad {p : PrimeChart.Pol k} (hp : p ≠ 0) :
    ∃ q : PrimeChart.Pol (Nat.card S), q ≠ 0 ∧ ∀ u, slice Sᶜ u p = 0 → eval (u ∘ places S) q = 0 := by
  classical
  obtain ⟨v,hv⟩ : ∃ v : Vec k, eval v p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun x => by rw [h,map_zero])
  refine ⟨slice S v p,fun h => ?_,fun u h => ?_⟩
  · exact hv (by rw [←eval_slice_of_agree S v v p (fun _ _ => rfl),h,map_zero])
  have he : S.piecewise u v = (Sᶜ).piecewise v u := by
    funext i
    by_cases h : i ∈ S <;> simp [Set.piecewise,h]
  rw [eval_slice,he]
  have ht := eval_slice Sᶜ u v p
  rw [h,map_zero] at ht
  convert ht.symm using 2
  congr 1
  funext i
  by_cases hi : i ∈ S <;> simp [Set.piecewise,hi]

end
end ZilberPink.Legendre.HeckeExcess
