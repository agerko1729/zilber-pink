import ZilberPink.CMHeightReduce
import ZilberPink.CMHeightLie
import ZilberPink.CMHeightMarking
import ZilberPink.CMHeightChart
import ZilberPink.AATLie
import ZilberPink.IntrinsicDetector
import ZilberPink.DomainBound
import ZilberPink.SmoothOrbit

/-!
# Intrinsic height of the elliptic Hodge tensors

Integral reduction controls the Lie space in an isometric marking.
The height of integral Hodge tensor bases is then bounded by the
uniform Lie generator estimate. At nonquadratic slopes the group
has generic dimension and the intrinsic height does not jump.
-/

namespace ZilberPink.Legendre

open Coordinates UpperCharts Tensor
noncomputable section

private theorem span_bound_of_group {B F : Mat 2} (hB : Polarized 1 label form B)
    (hF : Polarized 1 label form F) (he : pointGroup 1 label B = pointGroup 1 label F)
    {m : ℕ} (h : PointLieSpanBound hF m) : PointLieSpanBound hB m := by
  obtain ⟨I,T,h,h'⟩ := h
  refine ⟨I,T,h.trans ?_,h'⟩
  ext A
  change A ∈ lie (pointGroup 1 label F) ↔ A ∈ lie (pointGroup 1 label B)
  rw [he]

theorem CM.exists_marked_lie_bound {m : ℕ} {z : ℂ} (hz : z ∈ CM.Points m) :
    ∃ e : RationalChange 2, e.integral ∧
      (∀ v w, pairing form (e.l.mulVec v) (e.l.mulVec w) = pairing form v w) ∧
      ∃ hB : Polarized 1 label form (e.l * splitting z), PointLieSpanBound hB m := by
  obtain ⟨a,b,c,h⟩ := hz
  obtain ⟨g,u,v,w,he,hu,hv,hw⟩ := h.exists_reduced
  let e := CM.modularChange g
  have hp := CM.modularChange_isometry g
  have hB := (polarized h.upper).of_rational_isometry (polarized he.upper) e hp
  exact ⟨e,CM.modularChange_integral g,hp,hB,span_bound_of_group hB (polarized he.upper)
    (CM.modularChange_group g h.upper) (he.lie_bound hu hv hw)⟩

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (A : Parameter M)

theorem Parameter.intrinsicHeight_discriminant :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ {Z : Subvariety X} {x : X}, x ∈ (Z : Set X) →
      A.variation.dimPointLie x = A.variation.data.g Z → ∀ {m}, A.f x ∈ parameterPoints m →
      (A.variation.intrinsicHeight Z:ℝ) ≤ C * (1+(m:ℝ))^N := by
  obtain ⟨C,N,hC,h⟩ := A.variation.intrinsicHeight_of_lie_span form
  refine ⟨C,N,hC,fun {Z x} hx hm {m} hp => ?_⟩
  obtain ⟨e,he,hq,hB,hsp⟩ := CM.exists_marked_lie_bound (CM.primitivePoints_subset m hp.2)
  exact h Z x hx hm e he hq hB m hsp

theorem Parameter.intrinsicHeight_eq_generic (hs : M.Smooth) {Z : Subvariety X} {x : X}
    (hx : x ∈ (Z : Set X)) (he : A.f x ∉ exceptional) :
    A.variation.intrinsicHeight Z = A.variation.intrinsicHeight (whole X) := by
  let V := A.variation
  have hn : V.pointOrbitRank x ≠ 0 := mt (A.rank_zero x).mp he
  have h₀ : 0 ≤ V.pointOrbitRank x := Filtered.rank_nonneg _ _
  have h₁ := (V.domain_isGreatest Z).2 ⟨x,hx,rfl⟩
  have h₂ := V.domain_le_one (whole X)
  have hl : Z ≤ whole X := fun _ _ => Set.mem_univ _
  have h₃ := V.domain_mono hl
  exact V.intrinsicHeight_eq_of_group hs hl (V.group_eq_of_domain_eq_smooth hs hl (by omega))

end
end ZilberPink.Legendre
