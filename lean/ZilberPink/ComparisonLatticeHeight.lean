import ZilberPink.ComparisonLatticeMarks
import ZilberPink.ComparisonLatticeBases

/-!
# Height comparison is invariant under polarized rational isogeny

The estimates apply on noncompact bases. Even on an individual
subvariety, a generic marking transfers with polynomial loss
independent of the subvariety.
-/

namespace ZilberPink.Coordinates.Variation

open IntegralImages
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V W : Variation M r} {z : X} {e : RationalChange r} {c : ℂ}

theorem PathIsogeny.mark_height (h : V.PathIsogeny W z e c) :
    ∃ N : ℕ, ∀ (Z : Subvariety X) (s : V.GenericMark z Z),
      ∃ t : W.GenericMark z Z, t.x = s.x ∧ t.height ≤ (2+s.height)^N := by
  classical
  obtain ⟨S,hS⟩ := h.finite_mark_changes
  let p := W.testFormat
  choose d hd using fun f : RationalChange r => basisHeight_map (MTQuotient.ofChange f).l V.weight V.label p.1 p.2
  refine ⟨S.sup d,fun Z s => ?_⟩
  obtain ⟨t,ht,f,hf,he⟩ := hS _ s
  refine ⟨t,ht,?_⟩
  have hb : t.height ≤ (2+s.height)^d f :=
    hd f s.polarized t.polarized (he.map_lie h.weight s.polarized.basis t.polarized.basis)
  exact hb.trans (Nat.pow_le_pow_right (by omega) (Finset.le_sup hf))

theorem PathIsogeny.polynomial_height (h : V.PathIsogeny W z e c) (hv : V.PolynomialMarkedHeight) :
    W.PolynomialMarkedHeight := by
  obtain ⟨d,hd⟩ := hv.at_reference z
  obtain ⟨N,hN⟩ := h.mark_height
  refine ⟨z,(3+d)*N,fun Z hZ => ?_⟩
  obtain ⟨s,h⟩ := hd Z hZ
  obtain ⟨t,_,ht⟩ := hN _ s
  refine ⟨t,ht.trans ?_⟩
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have h₁ : 1 ≤ (2+M.chartCost Z)^d := one_le_pow₀ (by omega)
  exact (show 2+s.height ≤ 3*(2+M.chartCost Z)^d by omega).trans (mul_pow_le (by omega) 3 d)

theorem PathIsogeny.comparison_iff (h : V.PathIsogeny W z e c) :
    V.HasHeightComparison ↔ W.HasHeightComparison := by
  rw [V.hasHeightComparison_iff_marked_height,W.hasHeightComparison_iff_marked_height]
  exact ⟨h.polynomial_height,h.inv.polynomial_height⟩

theorem PolarizedIsogenies.comparison_iff (h : V.PolarizedIsogenies W) (hs : M.Smooth) :
    V.HasHeightComparison ↔ W.HasHeightComparison := by
  obtain ⟨_,_,_,hp⟩ := h.path hs
  exact hp.comparison_iff

end
end ZilberPink.Coordinates.Variation
