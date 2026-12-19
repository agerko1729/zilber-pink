import ZilberPink.ArithmeticLinePlane
import ZilberPink.RiemannArithmeticProjection

/-!
# Galois equivariance of the arithmetic curve projection
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffineLine

open RiemannCover

variable {P : Finset ℂ} (hP : ∀ a ∈ P, IsAlgebraic ℚ a) {x : Space P}
    (hx : IsAlgebraic ℚ (planePoint x).val)

def galoisAction : galoisGroup (planePoint x) →* MulAut ((model P).LoopCompletion x) :=
  (MulAut.congr (planeEquiv x).symm).toMonoidHom.comp (RiemannCover.galoisAction hP hx)

theorem galoisAction_plane (g : galoisGroup (planePoint x)) (y : (model P).LoopCompletion x) :
    planeEquiv x (galoisAction hP hx g y) = RiemannCover.galoisAction hP hx g (planeEquiv x y) :=
  (planeEquiv x).apply_symm_apply _

theorem galoisAction_apply_continuous (g : galoisGroup (planePoint x)) : Continuous (galoisAction hP hx g) :=
  (planeEquiv_symm_continuous x).comp
    ((continuous_galoisAction_apply hP hx g).comp (planeEquiv_continuous x))

theorem galoisAction_continuous (y : (model P).LoopCompletion x) : Continuous (fun g => galoisAction hP hx g y) :=
  (planeEquiv_symm_continuous x).comp ((continuous_galoisAction hP hx).comp
    (f := fun g => (g,planeEquiv x y)) (continuous_id.prodMk continuous_const))

end AffineLine

namespace ProjectiveModel.CurveProjection.Arithmetic

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)

theorem completed_galoisAction (g : hG.galoisGroup hx) (y : M.LoopCompletion x) :
    G.regular.completed x (hG.galoisAction hx g y) =
      AffineLine.galoisAction hG.punctures (x := G.f x) (hG.planePoint_algebraic hx) g.val (G.regular.completed x y) := by
  apply (AffineLine.planeEquiv (G.f x)).injective
  rw [AffineLine.galoisAction_plane,G.planeEquiv_completed,G.planeEquiv_completed]
  exact hG.galoisAction_val hx g y

end ProjectiveModel.CurveProjection.Arithmetic

end
end ZilberPink.Coordinates
