import ZilberPink.ABQOriginal
import ZilberPink.ABQWeight
import ZilberPink.ABTVolume
import ZilberPink.ABFTest

/-!
# The size calculation with the complex jet filtration

The basis spans the actual projected integral lattice.
The original size rule, cold grading, the top cardinality
bound and packet transport still need arithmetic input.
-/

namespace ZilberPink.DyadicOrbit.MatrixRows

open Module Coordinates Coordinates.Jets
noncomputable section

variable {Γ : Type} [Group Γ] {r d q : ℕ} (τ : Γ →* Matrix (Fin r) (Fin r) ℤ_[2])
    {G : Set (Mat r)} (b : Basis (Fin q) ℂ (groupPolynomials G d))
    (e : groupPolynomials G d ≃ₗ[ℂ] EuclideanSpace ℂ (Fin q))

def quotientLogVolume (k : ℝ) : ℝ := Real.log ‖(EuclideanSpace.basisFun (Fin q) ℂ).toBasis.det (b.map e)‖ / Real.log k

variable {S : (action τ d).Translates} {c a : ℕ} {j : Fin a → ℕ} {M : (action τ d).WireMeasurements c j}
    {δ m n s : ℕ} {φ : Vec δ → Mat r} {k C length B : ℝ}

theorem linearBound_of_shifted_packets (hq : finrank ℤ_[2] (lattice τ d) = q)
    (hb : Submodule.span ℤ (Set.range b) = integralPolynomials G d)
    (hk : 1 < k) (hc : 0 ≤ C) (hl : 0 < length) (hl' : length ≤ 1)
    (hm : ∀ i, ‖e (monomialOn G d i)‖ ≤ k^(C*(d:ℝ)))
    (H : Fin q → ℝ) (hH : ∀ i, -(C*d) ≤ H i)
    (hs : (action τ d).Clears s) (hp : S.Packets M m)
    (original top : ℝ)
    (hsize : flagSize q (B + digits k s) (quotientLogVolume b e k)
      (gradedWeight (pullback G d φ) n) (∑ i, H i) length ≤ original)
    (hgrade : original ≤ M.source + top)
    (htop : top ≤ 2*(Real.log ((action τ d).topOrder s) / Real.log k))
    (htarget : ∀ i, M.target i ≤ flagSize 1 B (-(C*d)) 0 (C*d) length) :
    LinearBound (4*C/length) d n G φ := by
  have hd : finrank ℂ (groupPolynomials G d) = q := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
  let D : (action τ d).OriginalBounds M k s d (weight (pullback G d φ) n) C length :=
    { endpoint := B
      logVolume := quotientLogVolume b e k
      dormant := ∑ i, H i
      volume_le := by
        rw [hq]
        exact Jets.log_volume_le G d b hb e _ hk hm
      dormant_ge := by
        rw [hq]
        calc
          _ = ∑ _i : Fin q, -(C*d) := by simp [mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun i _ => hH i
      original := original
      top := top
      source_rule := by rwa [hq,← gradedWeight_eq]
      grade_cold := hgrade
      top_le := htop
      target_rule := htarget }
  have h := hp.weight_le (D.sizeBounds (separates τ d) hs hk hc hl.le hl') hl
  unfold LinearBound
  rwa [hd,← hq]

end
end ZilberPink.DyadicOrbit.MatrixRows
