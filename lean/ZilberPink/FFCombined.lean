import ZilberPink.EARestriction
import ZilberPink.FFColumns
import ZilberPink.FFArithmetic

/-!
# Two subsystems detecting the orbit rank

The subsystems of the endomorphism variation have disjoint
spaces and their sum contains the brackets with the Hodge
grading. No orthogonality or joint saturation of their
lattices is needed. We use the sum of their polarizations
on the direct sum.
-/

namespace ZilberPink.Coordinates.Variation

variable {X : Type} [TopologicalSpace X] {n r s t : ℕ} {M : ProjectiveModel X n}

/-- Regard a subsystem as a slot of weight zero. -/
noncomputable def Subsystem.weighted {V : Variation M r} {E : IntegralEmbedding r s} (D : V.Subsystem E) :
    WeightedVariation M 0 := ⟨s, D.variation, rfl⟩

variable (V : Variation M r) {E : IntegralEmbedding (r * r) s} {F : IntegralEmbedding (r * r) t}
    (D : V.endomorphisms.Subsystem E) (H : V.endomorphisms.Subsystem F)
    (hd : Disjoint E.space F.space) (hc : V.CapturesBrackets (E.space ⊔ F.space))

include hd hc

theorem pointOrbitRank_subsystems (x : X) :
    (D.variation.directSum H.variation rfl).pointOrbitRank x = V.pointOrbitRank x := by
  let T := D.variation.directSum H.variation rfl
  have hx := V.covers x
  apply EndHodge.orbit_rank_of_injection (V.polarized x x hx) (T.polarized x x (T.covers x))
    (E.joinColumns F) (E.rational_joinColumns F) (E.injective_joinColumns F hd)
    (E.compatible_joinColumns F (D.basis x x hx) (H.basis x x hx) (D.compatible x x hx) (H.compatible x x hx))
  rw [E.range_joinColumns F]
  exact hc x

variable [IrreducibleSpace X]

theorem orbit_subsystems (Z : Subvariety X) :
    (D.variation.directSum H.variation rfl).data.a Z = V.data.a Z := by
  have hh := (D.variation.directSum H.variation rfl).domain_isGreatest Z
  rw [funext (V.pointOrbitRank_subsystems D H hd hc)] at hh
  exact hh.unique (V.domain_isGreatest Z)

theorem finiteOptima_of_subsystems (h : (D.weighted.plus H.weighted).V.FiniteOptima) : V.FiniteOptima :=
  h.shift 0 (fun Z => (V.orbit_subsystems D H hd hc Z).symm.trans (add_zero _).symm)

end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates.ModelObj

variable (S B : ModelObj) {r s t : ℕ} (V : Variation S.M r)
    {E : IntegralEmbedding (r * r) s} {F : IntegralEmbedding (r * r) t}
    (D : V.endomorphisms.Subsystem E) (H : V.endomorphisms.Subsystem F)
    (hd : Disjoint E.space F.space) (hc : V.CapturesBrackets (E.space ⊔ F.space))
    (hp : H.variation.data.p (whole S.X) = 0)
    (W : WeightedVariation B.M 0) (hB : B.M.StableOverAlgebraics)

include hd hc hp hB

/-- The moving subsystem is a local quotient on the complex
source. The other subsystem has period rank zero. -/
theorem finiteOptima_of_arithmetic_subsystems {g : S.X → B.X} (hg : S.M.RegularInCharts B.M g)
    (hq : (W.V.pullback hg).LocalHodgeQuotient D.variation) (h : B.ArithmeticJointFinite W) :
    V.FiniteOptima :=
  V.finiteOptima_of_subsystems D H hd hc
    (S.finiteOptima_plus_of_arithmetic_joint B W D.weighted H.weighted hg hB hq hp h)

theorem finiteOptima_of_subsystems_power {g : S.X → B.X} (hg : S.M.RegularInCharts B.M g)
    (hq : (W.V.pullback hg).LocalHodgeQuotient D.variation) (z : S.X) {k : ℕ} (hk : H.variation.dimPointLie z ≤ k)
    (h : (S.ambient.power B (k + 1)).ArithmeticPowerFinite (S.ambient.joint B W (k + 1))) :
    V.FiniteOptima :=
  V.finiteOptima_of_subsystems D H hd hc
    (S.finiteOptima_plus_of_arithmetic_power B W D.weighted H.weighted hg hB hq hp z hk h)

theorem finiteOptima_of_subsystems_pullbacks (L : List (WeightedVariation S.M 0))
    (hL : ∀ U ∈ L, ∃ (f : S.X → B.X) (hf : S.M.RegularInCharts B.M f), WeightedVariation.pullback hf W = U)
    (hq : (WeightedVariation.sum L).V.LocalHodgeQuotient D.variation) (h : B.ArithmeticJointFinite W) :
    V.FiniteOptima :=
  V.finiteOptima_of_subsystems D H hd hc
    (S.finiteOptima_plus_of_pullbacks B W D.weighted H.weighted L hL hq hp hB h)

end ZilberPink.Coordinates.ModelObj
