import ZilberPink.ACCAgreement
import ZilberPink.ACCIntegralRows
import ZilberPink.ABLFinite

/-!
# Degree-wise agreement under full infinitesimal monodromy

Each reference lattice has an integral geometric
subgroup dense in the generic group. The dyadic
image may be larger, if it satisfies the generic
group equations. The quantitative criterion uses
bounds on matrices in that reference lattice.
-/

namespace ZilberPink.Coordinates.Variation

open Set RationalLocus DyadicOrbit.MatrixRows
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {hs : M.Smooth} {z : X} (h : V.FullMonodromyLie hs z) (x : X)
    {Γ : Type} [Group Γ] (τ : Γ →* Square ℤ_[2] r) (d : ℕ)

include h in
theorem FullMonodromyLie.equationsAgree_of_dense
    (hτ : ∀ g, (τ g).map (algebraMap ℤ_[2] ℚ_[2]) ∈ points ℚ_[2] (V.genericGroup x))
    (hd : DenseAtDegree τ d (points ℚ_[2] (V.genericGroup x))) : EquationsAgree τ d (V.genericGroup x) :=
  DyadicOrbit.MatrixRows.equationsAgree_of_dense (V.integralLoops hs x) hτ hd (V.integralLoops_points hs x _) (h.integralLoops_dense x).ge

include h in
theorem FullMonodromyLie.equationsAgree_of_relIndex
    (hτ : ∀ g, (τ g).map (algebraMap ℤ_[2] ℚ_[2]) ∈ points ℚ_[2] (V.genericGroup x))
    (hi : τ.toHomUnits.range.relIndex (V.dyadicLoops hs x).toHomUnits.range ≠ 0) :
    EquationsAgree τ d (V.genericGroup x) :=
  h.equationsAgree_of_dense x τ d hτ (h.denseAtDegree_of_relIndex x τ hi d)

theorem uniform_generic_rows_of_loops (r d : ℕ) :
    ∃ t : ℕ, ∀ {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
      (V : Variation M r) (hs : M.Smooth) (z x : X), V.FullMonodromyLie hs z →
      ∀ (S : Set (V.genericLoops hs x)) (H : ℕ), Submonoid.closure S = ⊤ →
        (∀ g ∈ S, ∀ i j, ((V.integralLoops hs x g) i j).natAbs ≤ H) →
        BoundedRows (V.genericGroup x) d ((2+H)^t) := by
  obtain ⟨t,ht⟩ := uniform_rows_of_alphabet r d
  refine ⟨t,?_⟩
  intro X _ _ n M V hs z x h S H hS hb
  refine ht (V.integralLoops hs x) _ S H hS hb (V.rational_genericGroup hs x) ?_ (h.integralLoops_dense x).ge
  intro g
  rw [V.integralLoops_cast]
  exact g.property.1.2

end
end ZilberPink.Coordinates.Variation
