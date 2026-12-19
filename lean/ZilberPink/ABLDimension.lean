import ZilberPink.ABLGroup
import ZilberPink.ABLRestriction

/-!
# Dimension of the dyadic group polynomial lattice

Under full infinitesimal monodromy the rank of the integral
polynomial lattice on the compact dyadic group is the complex
dimension used in the jet calculation. The same is true on
any dyadic representation with containment and polynomial
density through the specified degree.
-/

namespace ZilberPink.Coordinates.Variation

open Set MatrixWords
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (z : X)

open Module RationalLocus DyadicOrbit.MatrixRows

private theorem loops_lattice (d : ℕ) :
    lattice (V.dyadicLoops hs z) d = functions (fun j => coordinates (V.integralLoops hs z j)) d ℤ_[2] := by
  unfold lattice restriction
  rw [LinearMap.range_comp,Submodule.range_subtype]
  rfl

variable {V hs z} (h : V.FullMonodromyLie hs z) (x : X) (d : ℕ)

include h in
theorem FullMonodromyLie.finrank_loops :
    finrank ℤ_[2] (lattice (V.dyadicLoops hs x) d) = finrank ℂ (Jets.groupPolynomials (V.genericGroup x) d) := by
  have hp (j) : (V.integralLoops hs x j).map (Int.castRingHom ℂ) ∈ V.genericGroup x := by
    rw [V.integralLoops_cast]
    exact j.property.1.2
  rw [loops_lattice,finrank_groupPolynomials _ d hp (h.integralLoops_dense x).ge,
    finrank_functions _ d ℤ_[2] (algebraMap ℤ_[2] ℚ_[2]) Subtype.val_injective,
    finrank_functions _ d ℂ (RingHom.id ℂ) Function.injective_id]

include h in
theorem FullMonodromyLie.finrank_of_dense {Γ : Type} [Group Γ] (τ : Γ →* Square ℤ_[2] r)
    (hτ : ∀ g, (τ g).map (algebraMap ℤ_[2] ℚ_[2]) ∈ points ℚ_[2] (V.genericGroup x))
    (hd : DenseAtDegree τ d (points ℚ_[2] (V.genericGroup x))) :
    finrank ℤ_[2] (lattice τ d) = finrank ℂ (Jets.groupPolynomials (V.genericGroup x) d) := by
  obtain ⟨e,_⟩ := exists_quotient_equiv τ d _ Subtype.val_injective hτ hd
  obtain ⟨f,_⟩ := exists_quotient_equiv _ d _ Subtype.val_injective (V.dyadicLoops_points hs x) (h.dyadicLoops_dense x d)
  exact (e.symm.trans f).finrank_eq.trans (h.finrank_loops x d)

include h in
theorem FullMonodromyLie.finrank_dyadicGroup :
    finrank ℤ_[2] (lattice (V.dyadicMatrices hs x) d) = finrank ℂ (Jets.groupPolynomials (V.genericGroup x) d) :=
  h.finrank_of_dense x d _ (V.dyadicMatrices_points hs x) (h.dyadicGroup_dense x d)

end
end ZilberPink.Coordinates.Variation
