import ZilberPink.QuadraticSliceAll

/-!
# Arithmetic of the deleted parameters of a quadratic slice
-/

namespace ZilberPink.PathCover.QuadraticSlice

open Coordinates PolynomialOpen AffinePrincipal Set Function MvPolynomial
noncomputable section
variable {d : ℕ} {p : Poly d} (q : AffinePrincipal.region p) (a b : Vec d)

theorem mapPlane_zero : mapPlane q a b (AffineLine.of 0 (zero_valid q a b)) = into p q := by
  unfold mapPlane
  apply congrArg (into p)
  apply Subtype.ext
  change vector q a b (AffineLine.coord (AffineLine.of 0 (zero_valid q a b))) = _
  rw [AffineLine.coord_of]
  simp [vector]

theorem mapPlane_one (x : AffinePrincipal.region p) :
    mapPlane q a (endTerm q a x) (AffineLine.of 1 (one_valid q a x)) = into p x := by
  unfold mapPlane
  apply congrArg (into p)
  apply Subtype.ext
  change vector q a (endTerm q a x) (AffineLine.coord (AffineLine.of 1 (one_valid q a x))) = _
  rw [AffineLine.coord_of,vector_one]

theorem algebraic_poles (K : Type*) [Field K] [Algebra K ℂ] (hp : ∀ i, IsAlgebraic K (p.coeff i))
    (hq : ∀ i, IsAlgebraic K (q.val i)) (ha : ∀ i, IsAlgebraic K (a i)) (hb : ∀ i, IsAlgebraic K (b i))
    (t : ℂ) (ht : t ∈ poles q a b) : IsAlgebraic K t := by
  let F := algebraicClosure K ℂ
  obtain ⟨P,hP⟩ : ∃ P : MvPolynomial (Fin d) F, P.map (algebraMap F ℂ) = p := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    obtain ⟨i,_,rfl⟩ := mem_coeffs_iff.mp hc
    exact ⟨⟨_,mem_algebraicClosure_iff.mpr (hp i)⟩,rfl⟩
  let f (i : Fin d) : Polynomial F :=
    Polynomial.C ⟨_,mem_algebraicClosure_iff.mpr (hq i)⟩ +
    Polynomial.X * Polynomial.C ⟨_,mem_algebraicClosure_iff.mpr (ha i)⟩ +
    Polynomial.X^2 * Polynomial.C ⟨_,mem_algebraicClosure_iff.mpr (hb i)⟩
  let Q := eval₂ Polynomial.C f P
  have he (z : ℂ) : Polynomial.aeval z Q = eval (vector q a b z) p := by
    let e := (Polynomial.aeval z : Polynomial F →ₐ[F] ℂ).toRingHom
    have hc : e.comp Polynomial.C = algebraMap F ℂ := by ext; simp [e]
    have hf : e ∘ f = vector q a b z := by
      ext i
      simp [f,e,vector]
      ring
    change e (eval₂ _ _ P) = _
    rw [eval₂_comp_left,hc,hf,eval₂_eq_eval_map,hP]
  have hne : Q ≠ 0 := by
    intro h
    apply q.property
    simpa [h,vector] using (he 0).symm
  have hal : IsAlgebraic F t := by
    refine ⟨Q,hne,?_⟩
    rw [he]
    exact not_not.mp fun h => (valid q a b t).mpr h ht
  exact not_not.mp fun h => (show Transcendental K t from h).algebraicClosure hal

end
end ZilberPink.PathCover.QuadraticSlice
