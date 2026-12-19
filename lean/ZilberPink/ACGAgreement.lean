import ZilberPink.ACGLine
import ZilberPink.ACGEquation
import ZilberPink.ACGEmbedding
import ZilberPink.ACGSpan
import ZilberPink.PointBasisHeight

/-!
# Agreement of equations from two tensor-line comparisons

The two directions are tested in different formats. The
reverse direction uses a rational determinant line from
the orbit basis in the tested degree.
-/

namespace ZilberPink.Coordinates.Tensor

open Set DyadicOrbit.MatrixRows DyadicOrbit.ShortRows
noncomputable section

variable {Γ : Type} [Group Γ] {r : ℕ}
    (τ : Γ →* Matrix (Fin r) (Fin r) ℤ_[2]) (w : ℤ) (a : Fin r → ℤ) (B : Mat r) (d : ℕ)

structure LineComparison : Prop where
  stable : let t := basisFormats r (MatrixWords.characterDegree w a)
    ∀ (G : Set (Mat r)) (D : LineDetector G), D.m = t.1 → D.k ≤ 3*t.2 →
      D.IsHodge w a B → D.IsStable τ
  hodge : ∀ (G : Set (Mat r)) (D : LineDetector G), D.m = d → D.k ≤ Fintype.card (Slot r d × Slot r d) →
    D.IsStable τ → D.IsHodge w a B

variable {τ w a B d} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem LineComparison.contained (hc : LineComparison τ w a B d) (hB : Polarized w a Q B) :
    ∀ g, (τ g).map (algebraMap ℤ_[2] ℚ_[2]) ∈ RationalLocus.points ℚ_[2] (pointGroup w a B) := by
  obtain ⟨D,hm,hk,_⟩ := detector_of_pointBasisHeight hB
  exact hc.stable _ D hm hk ((D.isHodge_iff hB).mpr Subset.rfl)

theorem LineComparison.agree (hc : LineComparison τ w a B d) (hB : Polarized w a Q B)
    {F : Frame (Poly.width r d)} {J : Finset (Fin (Poly.width r d))}
    (ho : OrbitBasis (coefficientAction τ d) F J) : EquationsAgree τ d (pointGroup w a B) := by
  obtain ⟨f⟩ := padic_complex_embedding 2
  obtain ⟨G,D,hm,hk,hs,ht⟩ := exists_hull_detector (inComplex τ f) (rows_inComplex f ho)
  have he := hc.hodge G D hm hk ((D.isStable_iff τ f).mpr hs)
  have hG := (D.isHodge_iff hB).mp he
  obtain ⟨E⟩ := exists_lineDetector (rational_pointGroup w a B hB.basis)
  have hs' := (E.isStable_iff τ f).mp (hc.contained hB)
  intro p
  rw [agree_range τ f d p]
  exact ⟨fun hp T hT => integral_vanishing_of_hull (ht _ (hG hT)) p hp,fun hp T hT => hp T (hs' hT)⟩

end
end ZilberPink.Coordinates.Tensor
