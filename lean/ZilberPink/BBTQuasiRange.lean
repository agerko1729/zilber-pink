import ZilberPink.BBTQuasiTest

/-!
# Algebraic closedness of joint values over the entire affine line
-/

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
