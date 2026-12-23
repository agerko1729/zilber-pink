import ZilberPink.BBTQuasiLimit

/-!
# Algebraic closedness of joint values over the entire affine line
-/

/-!
## Separating a test value from the entire fiber by one polynomial
-/

namespace ZilberPink.RiemannCover.LineProjection

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Coordinates Polynomial
variable {Ω : Type} [TopologicalSpace Ω] [T2Space Ω] (B : LineProjection Ω) {n : ℕ}

theorem separate_fiber (v : Ω → Fin (n+1) → ℂ) (hj : ∀ x, v x 0 = B.j x)
    (hv : ∀ i, B.Controlled (fun x => v x i)) (y : Fin (n+1) → ℂ) (p : PrimeChart.Pol (n+1))
    (hn : MvPolynomial.eval y p ≠ 0) (hz : ∀ x, B.j x = y 0 → MvPolynomial.eval (v x) p = 0) :
    ∃ r : PrimeChart.Pol (n+1), (∀ x, MvPolynomial.eval (v x) r = 0) ∧ MvPolynomial.eval y r ≠ 0 := by
  let f x := MvPolynomial.eval (v x) p
  have hf : B.Controlled f := Controlled.polynomial hv p
  obtain ⟨q,hq⟩ := B.sheets.equation hf.restrict
  let r := q.eval₂ (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) p
  have he (a : Fin (n+1) → ℂ) (t : punctured B.P) (ha : a 0 = t.val) :
      MvPolynomial.eval a r = ∏ i, (MvPolynomial.eval a p - f (B.sheets.list t i).val) := by
    have hc : (MvPolynomial.eval a).comp (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) =
        evalRingHom (a 0) := by ext <;> simp
    unfold r
    rw [hom_eval₂,hc,ha,← eval_map,hq,eval_prod]
    simp only [eval_sub,eval_X,eval_C,Function.comp_apply]
  refine ⟨r,?_,?_⟩
  · have hk : IsClosed {x | MvPolynomial.eval (v x) r = 0} :=
      isClosed_eq (r.continuous_eval.comp (continuous_pi fun i => (hv i).continuous)) continuous_const
    have hu : B.good ⊆ {x | MvPolynomial.eval (v x) r = 0} := by
      intro x hx
      let z : B.good := ⟨x,hx⟩
      change MvPolynomial.eval (v x) r = 0
      rw [he (v x) (B.π z) (hj x)]
      obtain ⟨i,hi⟩ := B.sheets.list_surj (rfl : B.π z = B.π z)
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [hi]
      exact sub_self _
    exact fun x => closure_minimal hu hk (B.dense_good x)
  rw [B.specialize_product y hf.continuous hz p r he]
  exact pow_ne_zero _ hn

end
end ZilberPink.RiemannCover.LineProjection

/-! ## Closedness of the set of joint values -/

namespace ZilberPink.RiemannCover.LineProjection

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Coordinates Polynomial
variable {Ω : Type} [TopologicalSpace Ω] [T2Space Ω] (B : LineProjection Ω) {n : ℕ}

/-- Joint values satisfy enough equations to characterize the image even
over the exceptional finite set. Separation on a fiber suffices. -/
theorem algebraic_range (F : Fin n → Ω → ℂ) (hF : ∀ i, B.Controlled (F i)) :
    ∃ G : Set (PrimeChart.Pol (n+1)), ∀ y,
      y ∈ range (fun x => Fin.cons (B.j x) (fun i => F i x)) ↔ ∀ p ∈ G, MvPolynomial.eval y p = 0 := by
  classical
  let v (x : Ω) : Fin (n+1) → ℂ := Fin.cons (B.j x) (fun i => F i x)
  have hv : ∀ i, B.Controlled (fun x => v x i) := Fin.cases B.controlled_j hF
  refine ⟨{p | ∀ x, MvPolynomial.eval (v x) p = 0},fun y => ⟨?_,?_⟩⟩
  · rintro ⟨x,rfl⟩ p hp
    exact hp x
  intro h
  by_contra hn
  let I := B.j ⁻¹' {y 0}
  letI : Fintype I := (B.finite _).fintype
  have hh (x : I) : ∃ j, y j ≠ v x.val j := by
    by_contra! he
    exact hn ⟨x.val,(funext he).symm⟩
  choose j hj using hh
  let p : PrimeChart.Pol (n+1) := ∏ x : I, (MvPolynomial.X (j x) - MvPolynomial.C (v x.val (j x)))
  have he (z : Fin (n+1) → ℂ) :
      MvPolynomial.eval z p = ∏ x : I, (z (j x) - v x.val (j x)) := by simp [p]
  have hp : MvPolynomial.eval y p ≠ 0 := by
    rw [he]
    exact Finset.prod_ne_zero_iff.mpr fun x _ => sub_ne_zero.mpr (hj x)
  have hz (x : Ω) (hx : B.j x = y 0) : MvPolynomial.eval (v x) p = 0 := by
    rw [he]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨x,hx⟩ : I)) (sub_self _)
  obtain ⟨r,hr,hr'⟩ := B.separate_fiber v (fun _ => rfl) hv y p hp hz
  exact hr' (h r hr)

end
end ZilberPink.RiemannCover.LineProjection
