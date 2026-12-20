import ZilberPink.BKUAnchorRank
import ZilberPink.BKUFieldOptimum
import ZilberPink.ProjectiveDensity

/-!
# Arithmetic competitors and anchors of optima

On an arithmetic input, every strict enlargement of an arithmetic
subvariety has an arithmetic enlargement of no greater defect.
Thus optimality among arithmetic competitors agrees with complex
optimality for arithmetic members. For a complex optimum,
descent is detected by a single point.
-/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (hb : B.M.StableOverAlgebraics)
    {A : Set B.X} {Z : Subvariety B.X}
include hb

theorem arithmetic_optima_eq (hA : Chow.DefinedOverAlgebraics B.M.chow A) :
    optima V.data.e (B.M.arithmeticInside A) =
      {Z ∈ optima V.data.e (inside A) | Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X)} := by
  ext Z
  constructor
  · intro h
    refine ⟨⟨h.1.1,fun Y hY hlt => ?_⟩,h.1.2⟩
    have he : V.data.a (hb.envelope Z) = V.data.a Z := by rw [(hb.envelope_eq_iff Z).mpr h.1.2]
    have hr := V.domain_envelope_of_le hb hlt.le he
    have hy : hb.envelope Y ∈ B.M.arithmeticInside A :=
      ⟨B.M.arithmeticClosure_minimal hA hY,hb.envelope_defined Y⟩
    have ht := h.2 _ hy (hlt.trans_le (hb.le_envelope Y))
    refine lt_of_lt_of_le ht ?_
    change V.data.a (hb.envelope Y) - sdim (hb.envelope Y) ≤ V.data.a Y - sdim Y
    rw [hr]
    exact sub_le_sub_left ((sdim_strictMono B.smooth.1).monotone (hb.le_envelope Y)) _
  rintro ⟨h,hd⟩
  exact ⟨⟨h.1,hd⟩,fun Y hY => h.2 Y hY.1⟩

theorem optimum_defined_iff_contains_neutral (hA : Chow.DefinedOverAlgebraics B.M.chow A)
    (hZ : Z ∈ optima V.data.e (inside A)) :
    Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) ↔
      ∃ x ∈ (Z : Set B.X), V.pointOrbitRank x = V.data.a (hb.envelope (ZilberPink.point x)) := by
  rw [← V.domain_envelope_iff_point hb]
  constructor
  · intro h
    rw [(hb.envelope_eq_iff Z).mpr h]
  intro h
  by_contra hn
  obtain ⟨h₁,h₂⟩ := V.optimum_envelope_gap hb hA hZ hn
  rw [h,sub_self] at h₂
  omega

theorem optimum_defined_iff_contains_algebraic (hA : Chow.DefinedOverAlgebraics B.M.chow A)
    (hZ : Z ∈ optima V.data.e (inside A)) :
    Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) ↔ ∃ x ∈ (Z : Set B.X), B.M.AlgebraicPoint x := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := Z.isIrreducible.1
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (B.M.nonzero x)
    obtain ⟨y,hy,_,_,ha⟩ := hb.exists_algebraicPoint_in_chart h hx hj Filter.univ_mem
    exact ⟨y,hy,ha⟩
  rintro ⟨x,hx,ha⟩
  have hd : Chow.DefinedOverAlgebraics B.M.chow {x} := by
    rw [← (isClosed_singleton (x:=x)).closure_eq]
    exact hb.closure_defined_of_algebraicPoint (by simpa using ha)
  apply (V.optimum_defined_iff_contains_neutral hb hA hZ).mpr
  exact ⟨x,hx,by rw [(hb.envelope_eq_iff (ZilberPink.point x)).mpr hd,V.domain_point]⟩

end
end ZilberPink.Coordinates.Variation
