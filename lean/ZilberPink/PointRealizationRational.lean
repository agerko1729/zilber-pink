import ZilberPink.PointRealizationVarying
import ZilberPink.RationalPowerCountable

/-!
# Pointwise realizations on rational affine targets

Allow the target equation, dimension, rank, variation and
matching point all to vary, requiring full monodromy on
the target. Nonmeagreness then gives a single target for
the pointwise comparison. This is a sufficient criterion.
-/

namespace ZilberPink.Coordinates

open Set AffinePrincipal
noncomputable section

namespace WeightedVariation

private abbrev Target := (d : ℕ) × {q : RationalPolynomial d // q ≠ 0}

private def model : Target → ModelObj
  | ⟨d,q,hq⟩ => obj (rationalMap d q) (rationalMap_ne hq)

private theorem countable_target : Countable Target := by
  haveI (d : ℕ) : Countable (RationalPolynomial d) := Cardinal.mk_le_aleph0_iff.mp
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  unfold Target
  infer_instance

variable {A : ModelObj} (V : WeightedVariation A.M 0)

/-- Full monodromy on the target prevents a new constant
variation from being selected separately for each fiber. -/
def rationalMatchPoints : Set A.X :=
  {x | ∃ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0),
    x ∈ V.fullMatchPoints (obj (rationalMap d q) (rationalMap_ne hq))}

theorem exists_stable_matches (h : ¬ IsMeagre (A.M.value ⁻¹' V.rationalMatchPoints)) :
    ∃ (B : ModelObj) (W : WeightedVariation B.M 0),
      B.M.StableOverAlgebraics ∧ ¬ IsMeagre (A.M.value ⁻¹' V.matchedPoints W) := by
  letI := countable_target
  have hn : ¬ IsMeagre (A.M.value ⁻¹' (⋃ i, V.fullMatchPoints (model i))) := by
    intro hh
    apply h
    apply hh.mono
    rintro x ⟨d,q,hq,hx⟩
    exact mem_iUnion.mpr ⟨⟨d,q,hq⟩,hx⟩
  obtain ⟨⟨d,q,hq⟩,U,_,_,hu⟩ := V.exists_full_matches model hn
  exact ⟨_,U,stable _ (rationalMap_algebraic q) (rationalMap_ne hq),hu⟩

theorem finiteOptima_of_rational_matches (ha : RationalWholeTest) (h : V.rationalMatchPoints = univ) :
    V.V.FiniteOptima := by
  apply V.V.finiteOptima_iff_nondense_slices.mpr
  intro C f hf _ _ he
  letI := C.M.locallyCompactSpace_points
  letI : Nonempty C.M.Points := Nonempty.map C.M.point inferInstance
  let P := pullback hf V
  have hm : P.rationalMatchPoints = univ := eq_univ_of_forall fun x =>
    show f x ∈ V.rationalMatchPoints from h.ge (mem_univ _)
  obtain ⟨B,W,hB,hn⟩ := P.exists_stable_matches (by
    rw [hm,preimage_univ]
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty)
  exact (P.openOrbitBound_of_matches W (ha.finiteOptima B hB W.V) hn).nondense he

end WeightedVariation
end
end ZilberPink.Coordinates
