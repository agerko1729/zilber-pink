import ZilberPink.ArithmeticLevelMove
import ZilberPink.ArithmeticTowerUniform
import ZilberPink.RiemannTowerConjugate

/-!
# Conjugate packet covers realize the Galois translates of the marking
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.CurveProjection.Arithmetic

open RiemannCover ZilberPink.Arithmetic Trace

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)

variable {W H D T : Type} [Group W] [Fintype D] [DecidableEq D] [Fintype T]
    (N : Markings W (M.LoopCompletion x) H D T (hG.galoisGroup hx))
    (hα : N.α = hG.galoisAction hx) {v : N.State} {m : ℕ}
    (L : G.planeModel.Tower (M.point x)) (hL : L.Realizes (N.finiteMatrices v m))

include hα hL in
omit [IrreducibleSpace X] in
theorem move_kernel_cover (g : N.kernel) (σ : baseAut (G.planePoint x))
    (hσ : Extends σ.val (hG.inclusion hx g.val)) (h : Model.PointedFixed (G.planeMark x) σ)
    {Q : Model P L.d} (e : L.N.Conjugate σ.val Q) :
    (L.move h e).Realizes (N.finiteMatrices (g • v) m) := by
  let β := hG.galoisAction hx g.val
  have he (a : M.LoopCompletion x) :
      G.planeCompletion x (β a) = profiniteAction _ σ (G.planeCompletion x a) := by
    rw [← galoisAction_eq hG.punctures (hG.planePoint_algebraic hx) g.val.val σ hσ]
    exact hG.galoisAction_val hx g.val a
  have ht := L.move_realizes h e hL β he
  intro a
  have hh := N.moved_kernel v m g a
  rw [hα] at hh
  exact (ht a).trans hh.symm

end ProjectiveModel.CurveProjection.Arithmetic

end
end ZilberPink.Coordinates
