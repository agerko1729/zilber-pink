import ZilberPink.FrozenOneArithmetic
import ZilberPink.FrozenOneCover

/-!
# Arithmetic tests on a single square

Equivariant pullbacks suffice for the arithmetic statement.
The criterion for unrestricted optima must also address
transcendental points of the square.
-/

namespace ZilberPink.Coordinates.FrozenOne

open Set CMSweep WeightedVariation
noncomputable section
variable {A B : ModelObj} {v w : ℤ} (W : WeightedVariation B.M w) (U C : WeightedVariation A.M v)
    {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)

theorem fixed_of_arithmetic_square (ha : A.M.StableOverAlgebraics) (hb : B.M.StableOverAlgebraics)
    (he : ∀ σ x, f (ha.act σ x) = hb.act σ (f x))
    (h : ArithmeticCompetitors (S:=B.product B) (W.V.productSum W.V rfl))
    (hu : (W.V.pullback hf).LocalHodgeRepresentation U.V) (hc : C.V.data.p (whole A.X) = 0) :
    ArithmeticCompetitors (U.plus C).V := by
  apply arithmeticCompetitors U C ha hc
  intro x hx
  let F := hf.segreMk (A.M.regular_const B.M (f x))
  have hh : (B.product B).M.StableOverAlgebraics := B.M.stableOverAlgebraics_segre B.M hb hb
  have heq (σ : ArithmeticAut) (y : A.X) :
      (⟨f (ha.act σ y),f x⟩ : (B.product B).X) = hh.act σ ⟨f y,f x⟩ := by
    have hx' : hb.act σ (f x) = f x := (he σ x).symm.trans (congrArg f (ha.act_of_algebraicPoint σ hx))
    exact (ProjectiveModel.Product.ext (he σ y) hx'.symm).trans (B.M.act_segre B.M hb hb σ ⟨f y,f x⟩).symm
  let V := pullback hf W
  have ht : ArithmeticCompetitors (pair V x).V := h.pullback F ha hh heq
  have hr : (pair V x).V.LocalHodgeRepresentation (pair U x).V :=
    representation_plus (representation_freeze (U:=V) (U':=U) hu x) hu
  exact ht.representation hr

theorem moving_arithmetic_square {z : B.X} (D : W.V.MonodromySplit B.smooth z)
    (hb : B.M.StableOverAlgebraics)
    (h : ArithmeticCompetitors (S:=B.product B) (D.moving.variation.productSum D.moving.variation rfl)) :
    ArithmeticCompetitors W.V := by
  have hj : ArithmeticCompetitors D.joint.V := fixed_of_arithmetic_square D.moving.weighted
    D.moving.weighted D.fixed.weighted B.M.regular_id hb hb (fun _ _ => rfl) h (.refl _) D.zero
  have he : D.joint.V.data.e = W.V.data.e := funext fun Y => by
    rw [Variation.source_defect_sdim,Variation.source_defect_sdim,D.orbit]
  simpa only [ArithmeticCompetitors,he] using hj

theorem square_iff_competitors_loss (hb : B.M.StableOverAlgebraics) :
    let V := W.V.productSum W.V rfl
    let hs : (B.product B).M.StableOverAlgebraics := B.M.stableOverAlgebraics_segre B.M hb hb
    V.FiniteOptima ↔ ArithmeticCompetitors (S:=B.product B) V ∧ GenericLoss (S:=B.product B) hs V := by
  intro V hs
  rw [arithmeticCompetitors_iff hs V]
  exact ⟨fun h => ⟨fun Y _ => (Variation.boundsDrops_of_finite (h _ Y.isClosed)).arithmetic,loss_of_finite hs V h⟩,
    fun h => finite_of_transfer hs V (generic_transfer hs V h.2) h.1⟩

end
end ZilberPink.Coordinates.FrozenOne
