import ZilberPink.ABLFinite
import ZilberPink.ABLDimension
import ZilberPink.ABQMatrix

/-!
# Index bound from full geometric monodromy

Fix the variation, a reference lattice and a degree.
The bound is polynomial in the relative index of a
supplied dyadic matrix image in the geometric loop image.
Containment in the dyadic points of the generic group
is needed. No realization of the image by Galois
automorphisms is asserted.
-/

namespace ZilberPink.Coordinates.Variation

open Set MatrixWords
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (z : X)

open Module RationalLocus DyadicOrbit DyadicOrbit.MatrixRows

variable {V hs z} (h : V.FullMonodromyLie hs z) (x : X) (d : ℕ)

include h in
theorem FullMonodromyLie.finiteSeparates : (action (V.dyadicLoops hs x) d).FiniteSeparates := by
  let σ := V.dyadicLoops hs x
  intro H hi y hy
  obtain ⟨p,hp⟩ := y.property
  apply (separates σ d)
  intro g
  let F := algebraMap ℤ_[2] ℚ_[2]
  let q := MvPolynomial.map F p.val
  have he (g) : MvPolynomial.eval (coordinates ((V.integralLoops hs x g).map (Int.castRingHom ℚ_[2]))) q =
      F ((action σ d).row g y) := by
    rw [← V.dyadicLoops_map,row_eq,← hp]
    change MvPolynomial.eval (F ∘ coordinates (σ g)) (MvPolynomial.map F p.val) =
      F (MvPolynomial.eval (coordinates (σ g)) p.val)
    rw [MvPolynomial.eval_map,← MvPolynomial.eval₂_comp]
  have hl := (h.finiteLoops_equations x H hi _ q).mp (fun j => (he j.val).trans
    (by rw [show (action σ d).row j.val y = 0 from hy j,map_zero]))
  have hz := hl _ (V.integralLoops_points hs x ℚ_[2] g)
  rw [he] at hz
  exact (map_eq_zero_iff F (IsFractionRing.injective ℤ_[2] ℚ_[2])).mp hz

include h in
theorem FullMonodromyLie.uniform_dyadic_index :
    let q := finrank ℂ (Jets.groupPolynomials (V.genericGroup x) d)
    ∃ t : ℕ, ∀ {Γ : Type} [Group Γ] (τ : Γ →* Square ℤ_[2] r),
      (∀ g, (τ g).map (algebraMap ℤ_[2] ℚ_[2]) ∈ points ℚ_[2] (V.genericGroup x)) →
      let N := τ.toHomUnits.range.relIndex (V.dyadicLoops hs x).toHomUnits.range
      N ≠ 0 → (action τ d).embedding.range.toAddSubgroup.index ≤ 2^(subgroupCost q N t) := by
  let σ := V.dyadicLoops hs x
  obtain ⟨t,ht⟩ := (action σ d).uniform_index (h.finiteSeparates x d)
  refine ⟨t,fun τ hτ hi => ?_⟩
  obtain ⟨f,hf⟩ := exists_equiv_common σ τ d Subtype.val_injective (V.dyadicLoops_points hs x) hτ
    (h.dyadicLoops_dense x d) (h.denseAtDegree_of_relIndex x τ hi d)
  have hl := ht (commonGroup σ τ) (by rwa [index_commonGroup]) _ f hf
  rw [index_commonGroup,h.finrank_loops x d] at hl
  exact hl

include h in
theorem FullMonodromyLie.polynomial_dyadic_index :
    let q := finrank ℂ (Jets.groupPolynomials (V.genericGroup x) d)
    ∃ C : ℕ, 0 < C ∧ ∀ {Γ : Type} [Group Γ] (τ : Γ →* Square ℤ_[2] r),
      (∀ g, (τ g).map (algebraMap ℤ_[2] ℚ_[2]) ∈ points ℚ_[2] (V.genericGroup x)) →
      let N := τ.toHomUnits.range.relIndex (V.dyadicLoops hs x).toHomUnits.range
      N ≠ 0 → (action τ d).embedding.range.toAddSubgroup.index ≤ C*N^(q^2) := by
  obtain ⟨t,ht⟩ := h.uniform_dyadic_index x d
  let q := finrank ℂ (Jets.groupPolynomials (V.genericGroup x) d)
  exact ⟨2^((2*q+t)*q),pow_pos (by decide) _,fun τ hτ hi => (ht τ hτ hi).trans (pow_cost_le q _ t hi)⟩

end
end ZilberPink.Coordinates.Variation
