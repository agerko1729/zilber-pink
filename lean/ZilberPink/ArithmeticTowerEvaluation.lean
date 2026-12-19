import ZilberPink.ArithmeticTowerSheet

/-!
# Marked coefficients of corresponding sheets agree
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.CurveProjection.Arithmetic

open RiemannCover ZilberPink.Arithmetic Trace

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)

open Matrix

variable {W H D T : Type} [Group W] [Fintype D] [DecidableEq D] [Fintype T]
    (N : Markings W (M.LoopCompletion x) H D T (hG.galoisGroup hx))
    (hα : N.α = hG.galoisAction hx) {v : N.State} {m : ℕ}
    (L : G.planeModel.Tower (M.point x)) (hL : L.Realizes (N.finiteMatrices v m))

variable (g : N.kernel) (σ : baseAut (G.planePoint x))
    (hσ : Extends σ.val (hG.inclusion hx g.val)) (h : Model.PointedFixed (G.planeMark x) σ)
    {Q : Model P L.d} (e : L.N.Conjugate σ.val Q)

/-- Read the matrix coefficient on a sheet by pairing with the marked row and column. -/
def sheetValue (b : N.State) (k : ℕ) (y : L.above) : ZMod (2^k) :=
  ((N.level k b).row ᵥ* (L.label (N.finiteMatrices b k) y).val.val) N.e

include hL in
omit [IrreducibleSpace X] in
theorem sheetValue_reach (a : M.LoopCompletion x) :
    hG.sheetValue hx N L v m (L.reach a) = red m (coefficient v.full N.e a) := by
  unfold sheetValue
  rw [L.label_reach hL,← N.level_coefficient]
  rfl

include hα hL hσ in
omit [IrreducibleSpace X] in
theorem conjugate_sheetValue {y : L.above} {t : (L.move h e).above}
    (ht : e.lift σ.property.1 y.val = t.val) :
    hG.sheetValue hx N (L.move h e) (g • v) m t = hG.sheetValue hx N L v m y := by
  obtain ⟨a,rfl⟩ := L.reach_surjective y
  have ht' : t = (L.move h e).reach (N.α g.val a) :=
    Subtype.ext (ht.symm.trans (hG.conjugate_reach hx N hα L g σ hσ h e a))
  have hm := hG.move_kernel_cover hx N hα L hL g σ hσ h e
  rw [ht',hG.sheetValue_reach hx N _ hm,hG.sheetValue_reach hx N _ hL,N.coefficient_smul,map_inv]
  exact congrArg (fun b => red m (coefficient v.full N.e b)) ((N.α g.val).symm_apply_apply a)

end ProjectiveModel.CurveProjection.Arithmetic

end
end ZilberPink.Coordinates
