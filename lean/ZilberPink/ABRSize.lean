import ZilberPink.ABRGrades
import ZilberPink.ABRGrowth
import ZilberPink.ABQJet

/-!
# The comparison needed from arithmetic measurements

Rank matching, admissibility and size inequalities
are inputs. The volume and the two flag weights use
the lattice and filtrations of the polynomial quotient.
-/

namespace ZilberPink.Coordinates.Jets

open Module DyadicOrbit DyadicOrbit.MatrixRows
noncomputable section

variable {r t : ℕ} (G : Set (Mat r)) (a : Fin r → ℤ) (B : Mat r)
    (φ : Vec t → Mat r) (d n : ℕ)

abbrev PolynomialBasis (G : Set (Mat r)) (d : ℕ) :=
  Basis (Fin (finrank ℂ (groupPolynomials G d))) ℂ (groupPolynomials G d)

/-- A sufficient comparison in the normalization per copy.
There is no assumption that the ambient geometric loops
are dense on this particular group. -/
def HasMeasuredBands (b : PolynomialBasis G d) (e : PolynomialGauge G d) (k C η : ℝ) : Prop :=
  let q := finrank ℂ (groupPolynomials G d)
  ∃ (Γ : Type) (_ : Group Γ) (τ : Γ →* Matrix (Fin r) (Fin r) ℤ_[2]),
    finrank ℤ_[2] (lattice τ d) = q ∧
    ∃ (s m h c : ℕ) (j : Fin h → ℕ) (S : (action τ d).Translates)
      (M : (action τ d).WireMeasurements c j) (L endpt original top : ℝ),
      η ≤ L ∧ L ≤ 1 ∧ (action τ d).Clears s ∧ S.Packets M m ∧
      flagSize q (endpt + digits k s) (quotientLogVolume b e k)
        (gradedWeight (pullback G d φ) n) (dormantWeight G a B d) L ≤ original ∧
      original ≤ M.source + top ∧ top ≤ 2*(Real.log ((action τ d).topOrder s) / Real.log k) ∧
      ∀ i, M.target i ≤ flagSize 1 endpt (-(C*d)) 0 (C*d) L

variable {G a B φ d n}

theorem HasMeasuredBands.linearBound {b : PolynomialBasis G d} {e : PolynomialGauge G d}
    {k C η : ℝ} (h : HasMeasuredBands G a B φ d n b e k C η)
    (hB : B.det ≠ 0) (hk : 1 < k) (hη : 0 < η) (hC : (radius a:ℝ) ≤ C)
    (hb : Submodule.span ℤ (Set.range b) = integralPolynomials G d)
    (hm : ∀ i, ‖e (monomialOn G d i)‖ ≤ k^(C*(d:ℝ))) :
    LinearBound (4*C/η) d n G φ := by
  obtain ⟨Γ,g,τ,hq,s,m,a',c,j,S,M,L,endpt,original,top,hL,hL',hs,hp,hsize,hgrade,htop,htarget⟩ := h
  letI := g
  have hc : 0 ≤ C := (Nat.cast_nonneg _).trans hC
  obtain ⟨H,hH,he⟩ := exists_dormantIndices G a B d hB
  have hlow (i) : -(C*d) ≤ H i := (neg_le_neg (mul_le_mul_of_nonneg_right hC
    (Nat.cast_nonneg _))).trans (abs_le.mp (hH i)).1
  rw [← he] at hsize
  have hi := linearBound_of_shifted_packets τ b e hq hb hk hc (hη.trans_le hL) hL' hm H hlow
    hs hp original top hsize hgrade htop htarget
  refine hi.trans ?_
  gcongr

end
end ZilberPink.Coordinates.Jets
