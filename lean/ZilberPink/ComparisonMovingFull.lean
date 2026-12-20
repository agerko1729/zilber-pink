import ZilberPink.ComparisonMovingQuotient
import ZilberPink.ComparisonMovingFrozen
import ZilberPink.ConstantPeriodImage
import ZilberPink.MKPeriod
import ZilberPink.UpperChartsOrbit

/-!
# Full period rank excludes frozen non-CM factors

A constant modular invariant forces the elliptic quotient to have
period rank zero. Its generic orbit dimension then contributes to
the defect of the whole system.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Set Coordinates UpperCharts
noncomputable section

variable {X I : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {Q : Matrix (Fin r) (Fin r) ℚ}
    {U : I → UpperCharts M} {Z : Subvariety X} {x : X}

theorem quotient_of_marked_blocks (hs : M.Smooth) (hw : V.weight = 1)
    (hU : ∀ x, MarkedBlocks V Q x (fun i => (U i).value x x)) (i : I) :
    V.LocalHodgeQuotient (U i).variation := by
  apply Variation.LocalHodgeQuotient.of_pointwise hs hw
  intro y
  obtain ⟨e,_,_,_,P,_⟩ := hU y
  have h : (MTQuotient.ofChange e).Compatible 1 V.label (V.H y y) V.label (e.l * V.H y y) := by
    intro t _
    change e.l * _ = _ * e.l
    simp only [torusOperator,Matrix.mul_inv_rev,Matrix.inv_eq_right_inv e.lv,mul_assoc,e.vl,mul_one]
  rw [hw]
  exact ⟨_,(P.compatible i).comp h⟩

theorem period_zero_of_constant_jValue (A : UpperCharts M) (hs : M.Smooth)
    (he : ∀ y ∈ (Z : Set X), A.jValue y = A.jValue x) : A.variation.data.p Z = 0 := by
  let hΓ := A.monodromy_le_level x
  apply A.variation.period_eq_zero_of_chosenPeriodMap_constant hΓ
  intro y hy z hz
  apply (A.variation.hodgePeriodMap_eq_iff hs hΓ y z).mp
  apply Subtype.ext
  apply Modular.injective_polarizedJ
  rw [A.period_jValue hs x y,A.period_jValue hs x z,he y hy,he z hz]

theorem defect_pos_of_frozen_factor (hs : M.Smooth) (hw : V.weight = 1)
    (hU : ∀ x, MarkedBlocks V Q x (fun i => (U i).value x x)) (i : I) (hx : x ∈ (Z : Set X))
    (he : ∀ y ∈ (Z : Set X), (U i).jValue y = (U i).jValue x)
    (hn : ¬QuadraticSlope ((U i).value x x)) : V.data.p Z < V.data.a Z := by
  let W := (U i).variation
  have hp : W.data.p Z = 0 := period_zero_of_constant_jValue (U i) hs he
  have h₁ : W.pointOrbitRank x ≠ 0 := mt ((U i).pointOrbitRank_zero_iff ((U i).covers x)).mp hn
  have h₂ : 0 ≤ W.pointOrbitRank x := Filtered.rank_nonneg ..
  have h₃ : W.pointOrbitRank x ≤ W.data.a Z := (W.domain_isGreatest Z).2 ⟨x,hx,rfl⟩
  have hq : V.LocalHodgeQuotient W := quotient_of_marked_blocks hs hw hU i
  have hl := hq.representation.period_add_orbit_le_of_zero hs hp
  omega

theorem frozen_of_full (hs : M.Smooth) (hw : V.weight = 1)
    (hU : ∀ x, MarkedBlocks V Q x (fun i => (U i).value x x))
    (he : V.data.p Z = V.data.a Z) : FrozenMatches U Z 0 := by
  intro x hx i _ hi _ _ _ _ hn _
  exact ((defect_pos_of_frozen_factor hs hw hU i hx hi hn).ne he).elim

end
end ZilberPink.Legendre.IsogenyHeight
