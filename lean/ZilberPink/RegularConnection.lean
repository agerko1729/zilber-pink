import ZilberPink.ArithmeticFrameChart
import ZilberPink.TupleDerivative

/-!
# Pullback of a regular connection along a relation chart

The marking form of a composite is the ambient marking form
applied to the chart derivative. If both matrices have entries
regular over the algebraic numbers along the chart, so does
their product.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {d m r : ℕ} {θ : Vec m → Mat r} {g : Vec d → Vec m} {t : Vec d}

/-- Chain rule for the left Maurer–Cartan form in standard coordinates. -/
theorem markingMatrix_comp (hθ : ∀ i j, DifferentiableAt ℂ (fun y => θ y i j) (g t))
    (hg : DifferentiableAt ℂ g t) :
    markingMatrix (θ ∘ g) t =
      markingMatrix θ (g t) * LinearMap.toMatrix' (fderiv ℂ g t).toLinearMap := by
  have hd (v : Vec d) : derivativeAt (θ ∘ g) t v = derivativeAt θ (g t) (fderiv ℂ g t v) := by
    ext i j
    exact DFunLike.congr_fun (fderiv_comp t (hθ i j) hg) v
  have he : markingForm (θ ∘ g) t = (markingForm θ (g t)).comp (fderiv ℂ g t).toLinearMap := by
    apply LinearMap.ext
    intro v
    funext ij
    change ((θ (g t))⁻¹ * derivativeAt (θ ∘ g) t v) ij.1 ij.2 = _
    rw [hd]
    rfl
  simp only [markingMatrix, he, LinearMap.toMatrix'_comp]

theorem regular_markingMatrix_comp (hθ : ∀ i j, AnalyticAt ℂ (fun y => θ y i j) (g 0))
    (hg : AnalyticAt ℂ g 0)
    (hD : ∀ j i, RegularOverAlgebraics g (fun t => fderiv ℂ g t (Pi.single j 1) i))
    (hω : ∀ ij k, RegularOverAlgebraics g (fun t => markingMatrix θ (g t) ij k))
    (ij : Fin r × Fin r) (j : Fin d) :
    RegularOverAlgebraics g (fun t => markingMatrix (θ ∘ g) t ij j) := by
  have ha : ∀ᶠ t in 𝓝 (0 : Vec d), ∀ i l, DifferentiableAt ℂ (fun y => θ y i l) (g t) :=
    eventually_all.mpr fun i => eventually_all.mpr fun l =>
      hg.continuousAt.eventually ((hθ i l).eventually_analyticAt.mono fun _ h => h.differentiableAt)
  apply (RegularOverAlgebraics.sum Finset.univ fun k => (hω ij k).mul (hD j k)).congr
  filter_upwards [ha, hg.eventually_analyticAt] with t ht ht'
  rw [markingMatrix_comp ht ht'.differentiableAt, Matrix.mul_apply]
  rfl

namespace Variation.FrameChart

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : Vec m} (b : V.FrameChart x) (C : Specialization.Chart x d)

/-- Arithmetic regularity of the ambient connection coefficients
along the relation locus. -/
def RegularConnection : Prop :=
  ∀ ij k, RegularOverAlgebraics C.g (fun t => markingMatrix b.θ (C.g t) ij k)

theorem regular_markingMatrix (hc : C.Regular) (hω : b.RegularConnection C)
    (ij : Fin r × Fin r) (j : Fin d) :
    RegularOverAlgebraics C.g (fun t => markingMatrix (b.θ ∘ C.g) t ij j) :=
  regular_markingMatrix_comp (by rw [C.center]; exact b.marking) C.analytic hc.partial hω ij j

/-- Rational polynomial relations at the center of the pulled-back
connection persist on the chart. -/
theorem relationsPersist (hc : C.Regular) (hω : b.RegularConnection C) :
    RelationsPersist (markingMatrix (b.θ ∘ C.g)) :=
  relationsPersist_of_regular C.relations (b.regular_markingMatrix C hc hω)

end Variation.FrameChart
end ZilberPink.Coordinates
