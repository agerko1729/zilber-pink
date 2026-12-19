import ZilberPink.ABRSize

/-!
# A lower bound on the volume in a measured band

The source contains the negative logarithm of the
volume. It is bounded above by the sum of the translated
packet targets. Here the active term need only be nonnegative.
-/

namespace ZilberPink.DyadicOrbit.Action.Translates

open Module
noncomputable section

variable {E Γ : Type} [AddCommGroup E] [Module ℤ_[2] E] [Group Γ]
    {A : Action Γ E} {S : A.Translates} {b c m : ℕ} {j : Fin b → ℕ} {M : A.WireMeasurements c j}

theorem Packets.source_le (h : S.Packets M m) {D : ℝ} (hd : ∀ i, M.target i ≤ D) :
    M.source ≤ finrank ℤ_[2] E * D := by
  have hh (i k) : M.push k (A.wireRow c (j k) (S.g i)) ≤ M.evaluation i k := by
    obtain ⟨g,he,hg⟩ := h.compare i
    have hv := hg k
    rwa [S.wire_transport c (h.width k) he] at hv
  calc
    _ ≤ ∑ i, ∑ k, M.push k (A.wireRow c (j k) (S.g i)) :=
      M.kernel _ h.admitted (fun k => S.wire_injective c (j k))
    _ ≤ ∑ i, ∑ k, M.evaluation i k := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hh i k
    _ ≤ ∑ _i : Fin (finrank ℤ_[2] E), D := Finset.sum_le_sum fun i _ => (M.grade i).trans (hd i)
    _ = _ := by simp

end
end ZilberPink.DyadicOrbit.Action.Translates

namespace ZilberPink.Coordinates.Jets

open Module DyadicOrbit DyadicOrbit.MatrixRows
noncomputable section

variable {r t d n : ℕ} {G : Set (Mat r)} {a : Fin r → ℤ} {B : Mat r}
    {φ : Vec t → Mat r} {b : PolynomialBasis G d} {e : PolynomialGauge G d}
    {k C η : ℝ}
local notation "q" => finrank ℂ (groupPolynomials G d)

theorem HasMeasuredBands.volume_ge (h : HasMeasuredBands G a B φ d n b e k C η)
    (hB : B.det ≠ 0) (hk : 1 < k) (hη : 0 ≤ η) (hC : (radius a:ℝ) ≤ C) :
    -(3*C*d*q) ≤ quotientLogVolume b e k := by
  obtain ⟨Γ,g,τ,hq,s,m,a',c,j,S,M,L,endpt,original,top,hL,hL',hs,hp,hsize,hgrade,htop,htarget⟩ := h
  letI := g
  have hc : 0 ≤ C := (Nat.cast_nonneg _).trans hC
  have hl : 0 ≤ L := hη.trans hL
  obtain ⟨H,hH,he⟩ := exists_dormantIndices G a B d hB
  have hd : -(C*d*q) ≤ dormantWeight G a B d := calc
    _ = ∑ _i : Fin q, -(C*d) := by simp [mul_comm]
    _ ≤ ∑ i, H i := Finset.sum_le_sum fun i _ => (neg_le_neg (mul_le_mul_of_nonneg_right hC
      (Nat.cast_nonneg _))).trans (abs_le.mp (hH i)).1
    _ = _ := he
  have h₁ := hp.source_le htarget
  have h₂ := (action τ d).log_index_nonneg (separates τ d) hk
  rw [(action τ d).log_topOrder (separates τ d) hs,hq] at htop
  simp only [hq,flagSize,Nat.cast_one] at h₁
  rw [flagSize,gradedWeight_eq] at hsize
  have h₃ := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hL')
  have h₄ : 0 ≤ L * (weight (pullback G d φ) n : ℝ) := by positivity
  have h₅ : 0 ≤ L*C*d*q := by positivity
  linarith only [h₁,h₂,h₃,h₄,h₅,hsize,hgrade,htop]

end
end ZilberPink.Coordinates.Jets
