import ZilberPink.ABLBounds
import ZilberPink.ABGPacket
import ZilberPink.ABFTest

/-!
# From measured packets to the complex jet test

The measurement bounds must hold with the complex jet
weight and dyadic lattice rank appearing in the statement.
Once given, containment of the dyadic matrices in the
rational group suffices. No density assumption occurs
in this implication.
-/

namespace ZilberPink.DyadicOrbit.MatrixRows

open Module Coordinates Coordinates.Jets
noncomputable section

variable {Γ : Type} [Group Γ] {r : ℕ} (τ : Γ →* Matrix (Fin r) (Fin r) ℤ_[2])
    {G : Set (Mat r)} (hG : RationalGroup G)
    (hτ : ∀ g, (τ g).map (algebraMap ℤ_[2] ℚ_[2]) ∈ RationalLocus.points ℚ_[2] G)
    {b c k l m n : ℕ} {j : Fin b → ℕ} {φ : Vec k → Mat r}
    {S : (action τ l).Translates} {M : (action τ l).WireMeasurements c j} {C length : ℝ}

include hG hτ in
theorem linearBound_of_packets (h : S.Packets M m) (B : SizeBounds M l (weight (pullback G l φ) n) C length)
    (hc : 0 ≤ C) (hl : 0 < length) : LinearBound (4*C/length) l n G φ :=
  (h.weight_le B hl).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (finrank_le_groupPolynomials τ l hG hτ))
    (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hc) hl.le) (Nat.cast_nonneg _)))

end
end ZilberPink.DyadicOrbit.MatrixRows
