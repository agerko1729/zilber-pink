import ZilberPink.BoundaryProductEquation
import ZilberPink.BoundaryCMFlip

/-! A finite set of forbidden slices for a product of one-variable polynomials. -/

namespace ZilberPink.Legendre.RealCM.Boundary

open MvPolynomial Coordinates
noncomputable section
variable {k : ℕ}

def chartFactor (f : Fin k → Polynomial ℂ) (s : Finset (Fin k)) (i : Fin k) : Polynomial ℂ :=
  if i ∈ s then (f i).reverse else f i

variable {A : Set (Vec k)} {f : Fin k → Polynomial ℂ} {s : Finset (Fin k)} {x : Vec k}

theorem chartFactor_eval (hx : ∀ i ∈ s, x i ≠ 0) :
    (∏ i, (chartFactor f s i).eval (flip s x i)) =
      (∏ i, (f i).eval (x i)) * ∏ i ∈ s, (flip s x i) ^ (f i).natDegree := by
  classical
  have he (i) : (chartFactor f s i).eval (flip s x i) =
      (f i).eval (x i) * if i ∈ s then (flip s x i) ^ (f i).natDegree else 1 := by
    by_cases h : i ∈ s
    · simp only [chartFactor,flip,h,if_true]
      exact reverse_value _ (hx i h)
    simp only [chartFactor,flip,h,if_false,mul_one]
  simp only [he,Finset.prod_mul_distrib,Finset.prod_ite_mem,Finset.univ_inter]

theorem chartFactor_ne (h : ∀ x ∈ A, (∏ i, (f i).eval (x i)) ≠ 0) (hx : x ∈ chart s A) :
    (∏ i, (chartFactor f s i).eval (x i)) ≠ 0 := by
  obtain ⟨y,⟨hy,hn⟩,rfl⟩ := hx
  rw [chartFactor_eval hn]
  refine mul_ne_zero (h y hy) (Finset.prod_ne_zero_iff.mpr fun i hi => ?_)
  rw [flip,if_pos hi]
  exact pow_ne_zero _ (inv_ne_zero (hn i hi))

/-- The slices are the roots of the original or reversed coordinate factors. -/
theorem exists_root_slices (hf : ∀ i, f i ≠ 0)
    (h : ∀ x ∈ A, (∏ i, (f i).eval (x i)) ≠ 0) (s : Finset (Fin k)) :
    ∃ T : Finset (Fin k × ℂ), (∀ t ∈ T, (t.1 ∈ s → t.2 ≠ 0) ∧ ∀ x ∈ chart s A, x t.1 ≠ t.2) ∧
      ∀ x : Vec k, (∏ i, (chartFactor f s i).eval (x i)) = 0 → ∃ t ∈ T, x t.1 = t.2 := by
  classical
  let g := chartFactor f s
  let T := Finset.univ.biUnion (fun i => (g i).roots.toFinset.image (Prod.mk i))
  have hne (i) : g i ≠ 0 := by
    unfold g chartFactor
    split_ifs
    · exact mt Polynomial.reverse_eq_zero.mp (hf i)
    exact hf i
  refine ⟨T,?_,?_⟩
  · intro t ht
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hi
    have he : (g i).eval b = 0 := (Polynomial.mem_roots (hne i)).mp (Multiset.mem_toFinset.mp hb)
    constructor
    · intro hi' he'
      change i ∈ s at hi'
      change b = 0 at he'
      rw [he',show g i = (f i).reverse from if_pos hi'] at he
      exact reverse_origin (hf i) he
    intro x hx hh
    change x i = b at hh
    exact chartFactor_ne h hx (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hh];exact he))
  intro x hx
  obtain ⟨i,hi,he⟩ := Finset.prod_eq_zero_iff.mp hx
  have hb : x i ∈ (g i).roots.toFinset := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hne i)).mpr he)
  exact ⟨(i,x i),Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image_of_mem _ hb⟩,rfl⟩

end
end ZilberPink.Legendre.RealCM.Boundary
