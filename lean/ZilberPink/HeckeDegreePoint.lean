import ZilberPink.HeckeDegreeSheet
import ZilberPink.CMSeparateParameters
import ZilberPink.ArithmeticModel
import ZilberPink.OCBasis
import Mathlib.Analysis.Complex.Convex

/-!
# Bounding a Hecke determinant from an arithmetic equation

At a pair with either parameter transcendental, even one equation with
algebraic coefficients in the two j-values bounds their least determinant.
The orbit over the algebraic numbers forces vanishing on a whole sheet.
-/

namespace ZilberPink.Legendre

open Filter Set Coordinates MvPolynomial CM CM.HeckeDegree
open scoped Topology
noncomputable section

namespace IsogenyHeight

private theorem algebraic_parameter {x : ℂ}
    (hc : (range fun σ : ArithmeticAut => jInvariant (σ x)).Countable) : IsAlgebraic ℚ x := by
  apply algebraic_of_countable_orbit
  apply ((twice.finite_toSet.countable).union (hc.biUnion fun a _ => (finite_jInvariant_fiber a).countable)).mono
  rintro _ ⟨σ,rfl⟩
  by_cases h : σ x ∈ twice
  · exact Or.inl h
  have ht : σ x ≠ 0 ∧ σ x ≠ 1 := by simpa [twice] using h
  exact Or.inr (mem_iUnion₂.mpr ⟨_,⟨σ,rfl⟩,ht.1,ht.2,rfl⟩)

theorem equation_on_sheet {x y : ℂ} (h : 0 < matchIndex x y)
    (ht : ¬ IsAlgebraic ℚ x ∨ ¬ IsAlgebraic ℚ y)
    {P : MvPolynomial (Fin 2) ℂ} (ha : ∀ e, IsAlgebraic ℚ (P.coeff e))
    (he : eval ![jInvariant x,jInvariant y] P = 0) :
    ∀ z : ℂ, 0 < z.im → eval (sheet (matchIndex x y) z) P = 0 := by
  let N := matchIndex x y
  let f := fun z => eval (sheet N z) P
  let U := {z : ℂ | 0 < z.im}
  have hf : AnalyticOnNhd ℂ f U := by
    intro z hz
    apply AnalyticAt.aeval_mvPolynomial _ P
    intro i
    fin_cases i
    · exact ((Delta.modular_J.analytic _ (d_pos h hz)).comp
        (analyticAt_const.mul analyticAt_id)).add analyticAt_const
    exact (Delta.modular_J.analytic _ hz).add analyticAt_const
  rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected (convex_halfSpace_im_gt 0).isPreconnected with hall | hdisc
  · exact fun z hz => hall hz
  let Z := {z | f z = 0} ∩ U
  have hc : Z.Countable := (HereditarilyLindelofSpace.isLindelof Z).countable_of_isDiscrete
    (isDiscrete_of_codiscreteWithin hdisc)
  have hv (σ : ArithmeticAut) : ∃ z ∈ Z, sheet N z = ![jInvariant (σ x),jInvariant (σ y)] := by
    have hi : matchIndex (σ x) (σ y) = N := matchIndex_map σ.toRingEquiv x y
    obtain ⟨z,hz,heq⟩ := sheet_of_index_pos (hi.symm ▸ (show 0 < N from h))
    rw [hi] at heq
    refine ⟨z,⟨?_,hz⟩,heq⟩
    have hm : ![jInvariant (σ x),jInvariant (σ y)] = σ ∘ ![jInvariant x,jInvariant y] := by
      ext i
      fin_cases i
      · exact (map_jInvariant σ.toRingEquiv x).symm
      · exact (map_jInvariant σ.toRingEquiv y).symm
    change eval (sheet N z) P = 0
    rw [heq,hm,eval_arithmetic σ _ ha,he,map_zero]
  exfalso
  rcases ht with hx | hy
  · refine hx (algebraic_parameter ((hc.image fun z => sheet N z 0).mono ?_))
    rintro _ ⟨σ,rfl⟩
    obtain ⟨z,hz,heq⟩ := hv σ
    exact ⟨z,hz,congrFun heq 0⟩
  refine hy (algebraic_parameter ((hc.image fun z => sheet N z 1).mono ?_))
  rintro _ ⟨σ,rfl⟩
  obtain ⟨z,hz,heq⟩ := hv σ
  exact ⟨z,hz,congrFun heq 1⟩

/-- The convention for an unmatched pair gives index zero. -/
theorem matchIndex_le_degree {x y : ℂ} (ht : ¬ IsAlgebraic ℚ x ∨ ¬ IsAlgebraic ℚ y)
    {P : MvPolynomial (Fin 2) ℂ} (hp : P ≠ 0) (ha : ∀ e, IsAlgebraic ℚ (P.coeff e))
    (he : eval ![jInvariant x,jInvariant y] P = 0) : matchIndex x y ≤ P.degreeOf 1 := by
  by_cases h : 0 < matchIndex x y
  · exact degree_of_sheet h hp (equation_on_sheet h ht ha he)
  omega

end IsogenyHeight
end
end ZilberPink.Legendre
