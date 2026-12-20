import ZilberPink.BoundaryCMCriterion
import ZilberPink.BoundaryProductRoots
import ZilberPink.BoundaryProductFlip

/-! Simultaneous CM finiteness for nonzero levels of a product of nonconstant coordinate polynomials. -/

namespace ZilberPink.Legendre.RealCM.Boundary

open MvPolynomial Coordinates
noncomputable section
variable {k : ℕ}

variable {A : Set (Vec k)} {f : Fin k → Polynomial ℂ} {p : Poly k} {c : ℂ}

/-- It suffices to find a product expression separately in each boundary direction. -/
theorem covered_of_directional_products (h : ∀ j : Fin k, ∃ (f : Fin k → Polynomial ℂ) (p : Poly k),
    (∀ i, f i ≠ 0 ∧ p.degreeOf i ≤ (f i).natDegree) ∧ p.degreeOf j < (f j).natDegree ∧
    ∀ v ∈ A, (∏ i, (f i).eval (v i)) = eval v p ∧ eval v p ≠ 0) : Covered A := by
  intro s j hj
  obtain ⟨f,p,hf,hj',he⟩ := h j
  have hne (v) (hv : v ∈ A) : (∏ i, (f i).eval (v i)) ≠ 0 := (he v hv).1.trans_ne (he v hv).2
  obtain ⟨T,hT,ht⟩ := exists_root_slices (fun i => (hf i).1) hne s
  let n := fun i => (f i).natDegree
  have he' (x : Vec k) (hx : x ∈ chart s A) :
      (∏ i, (chartFactor f s i).eval (x i)) = eval x (chartPolynomial p n s) := by
    obtain ⟨v,⟨hv,hn⟩,rfl⟩ := hx
    rw [chartFactor_eval hn,chartPolynomial_eval (fun i _ => (hf i).2) hn,(he v hv).1]
  refine ⟨T,hT,fun x hx hx' => ht x ?_⟩
  rw [product_on_hull _ _ he' x hx,chartPolynomial_zero hj hj' hx']

theorem covered_of_lower_product (hd : ∀ i, p.degreeOf i < (f i).natDegree)
    (he : ∀ v ∈ A, (∏ i, (f i).eval (v i)) = eval v p ∧ eval v p ≠ 0) : Covered A :=
  covered_of_directional_products fun j =>
    ⟨f,p,fun i => ⟨Polynomial.ne_zero_of_natDegree_gt ((Nat.zero_le _).trans_lt (hd i)),(hd i).le⟩,hd j,he⟩

theorem covered_productLevel (hf : ∀ i, 0 < (f i).natDegree) (hc : c ≠ 0) : Covered (productLevel f c) := by
  apply covered_of_lower_product (f:=f) (p:=C c)
  · intro i
    simpa using hf i
  intro v hv
  rw [eval_C]
  exact ⟨hv,hc⟩

theorem finite_productLevel (hf : ∀ i, 0 < (f i).natDegree) (hc : c ≠ 0) :
    (simultaneous (productLevel f c)).Finite :=
  (covered_productLevel hf hc).finite

open ModelObj Factors TriangleCusp

theorem finite_optima_productLevel (hf : ∀ i, 0 < (f i).natDegree) (hc : c ≠ 0)
    {Y : Subvariety (power k).X} (hd : (joint k).V.data.e Y ≤ 1)
    (hi : ∀ x ∈ (Y : Set (power k).X), ∏ i, (f i).eval (js (origin.slot line k) x i) = c) :
    (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite :=
  (covered_productLevel hf hc).finiteOptima hd hi

end
end ZilberPink.Legendre.RealCM.Boundary
