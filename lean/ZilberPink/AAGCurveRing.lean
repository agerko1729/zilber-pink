import ZilberPink.AAGCurveDefs
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Module finiteness of the affine coordinate ring of a curve projection

Use rings of functions on the points. Pull back the line
coordinate and invert its differences with the deleted values,
then adjoin the chart coordinates of the curve.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection

open Set

noncomputable section

variable {T : Type} [TopologicalSpace T] {n : ℕ} {N : ProjectiveModel T n}
  {P : Finset ℂ} (G : N.CurveProjection P)

def lineRing : Subalgebra ℂ (T → ℂ) := Algebra.adjoin ℂ
  (insert (AffineLine.coord ∘ G.f) (range (fun (z : ↥P) (x : T) => (AffineLine.coord (G.f x) - z.val)⁻¹)))

def chartEntry (i : Fin n) (x : T) := N.chart G.j x i

def curveRing : Subalgebra G.lineRing (T → ℂ) := Algebra.adjoin G.lineRing (range G.chartEntry)

theorem integral_chartEntry (i : Fin n) : IsIntegral G.lineRing (G.chartEntry i) := by
  let t : G.lineRing := ⟨AffineLine.coord ∘ G.f,Algebra.subset_adjoin (mem_insert _ _)⟩
  let e := Polynomial.eval₂RingHom (algebraMap ℂ G.lineRing) t
  obtain ⟨q,hq,he⟩ := G.monic i
  refine ⟨q.map e,hq.map _,?_⟩
  funext x
  let v := Pi.evalRingHom (fun _ : T => ℂ) x
  let r := algebraMap G.lineRing (T → ℂ)
  have hv : (v.comp r).comp e = Polynomial.evalRingHom (AffineLine.coord (G.f x)) := by
    apply RingHom.ext
    intro p
    change (v.comp r) (p.eval₂ (algebraMap ℂ G.lineRing) t) = _
    rw [Polynomial.hom_eval₂]
    have ht : (v.comp r).comp (algebraMap ℂ G.lineRing) = RingHom.id ℂ := RingHom.ext fun _ => rfl
    rw [ht]
    rfl
  change v ((q.map e).eval₂ r (G.chartEntry i)) = 0
  rw [Polynomial.hom_eval₂,Polynomial.eval₂_map,hv]
  exact he x

theorem finite_curveRing : Module.Finite G.lineRing G.curveRing := by
  apply Algebra.finite_adjoin_of_finite_of_isIntegral (finite_range G.chartEntry)
  rintro _ ⟨i,rfl⟩
  exact G.integral_chartEntry i

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection
