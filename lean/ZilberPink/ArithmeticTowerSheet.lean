import ZilberPink.ArithmeticTowerEmbeddings
import ZilberPink.RiemannTowerEquiv

/-!
# Conjugation of individual sheets and their matrix labels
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

variable (g : N.kernel) (σ : baseAut (G.planePoint x))
    (hσ : Extends σ.val (hG.inclusion hx g.val)) (h : Model.PointedFixed (G.planeMark x) σ)
    {Q : Model P L.d} (e : L.N.Conjugate σ.val Q)

include hα hσ in
omit [IrreducibleSpace X] [Fintype T] in
theorem conjugate_reach (a : M.LoopCompletion x) :
    e.lift σ.property.1 (L.reach a).val = ((L.move h e).reach (N.α g.val a)).val := by
  change e.lift σ.property.1 (L.N.turn _ (G.planeCompletion x a) L.u) =
    Q.turn _ (G.planeCompletion x (N.α g.val a)) (e.lift σ.property.1 L.u)
  rw [hα,hG.galoisAction_val]
  exact RiemannCover.galoisAction_matches hG.punctures (hG.planePoint_algebraic hx) g.val.val σ hσ _ _ _ e L.u

include hα hL hσ in
omit [IrreducibleSpace X] in
theorem conjugate_sheet (y : L.above) :
    ∃ t : (L.move h e).above, e.lift σ.property.1 y.val = t.val ∧
      let C := reduceUnit (red m) (N.change g v)
      ((L.move h e).label (N.finiteMatrices (g • v) m) t).val =
        C⁻¹ * (L.label (N.finiteMatrices v m) y).val * C := by
  obtain ⟨a,rfl⟩ := L.reach_surjective y
  let b := N.α g.val a
  have hb : (N.α g.val).symm b = a := (N.α g.val).symm_apply_apply a
  have ht := hG.move_kernel_cover hx N hα L hL g σ hσ h e
  refine ⟨(L.move h e).reach b,hG.conjugate_reach hx N hα L g σ hσ h e a,?_⟩
  rw [(L.move h e).label_reach ht,L.label_reach hL]
  have h' := N.moved_matrices v m g b
  rw [hb] at h'
  exact h'

end ProjectiveModel.CurveProjection.Arithmetic

end
end ZilberPink.Coordinates
