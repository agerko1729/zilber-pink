import ZilberPink.ABIDirections
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank and vanishing order from a finite evaluation matrix
-/

namespace ZilberPink.Coordinates.Jets

open Filter Module Precision.Locus
open scoped Topology
noncomputable section

variable {k d j : ℕ} {Q : Type} [AddCommGroup Q] [Module ℂ Q]
    (F : Q →ₗ[ℂ] (Vec d → ℂ)) (hF : ∀ v, AnalyticAt ℂ (F v) 0)
    (L : Vec k →L[ℂ] Vec d) (hL : Function.Surjective L)

abbrev Tests (k j : ℕ) := Fin j × (Fin k → Fin j)

def testRow (F : Q →ₗ[ℂ] (Vec d → ℂ)) (L : Vec k →L[ℂ] Vec d) (w : Tests k j) (v : Q) : ℂ :=
  iteratedDeriv w.1.val (fun t : ℂ => F v (t • L (grid w.2))) 0

def tests (j : ℕ) : Q →ₗ[ℂ] (Tests k j → ℂ) where
  toFun v w := testRow F L w v
  map_add' v u := by
    ext w
    have h (v) : AnalyticAt ℂ (fun t : ℂ => F v (t • L (grid w.2))) 0 :=
      (along_line (hF v) _).1
    simp only [testRow,map_add,Pi.add_apply]
    exact iteratedDeriv_fun_add (h v).contDiffAt (h u).contDiffAt
  map_smul' c v := by
    ext w
    simp only [testRow,map_smul,Pi.smul_apply,smul_eq_mul,iteratedDeriv_const_mul_field,RingHom.id_apply]

include hL in
theorem ker_tests (j : ℕ) : (tests F hF L j).ker = vanishing F j := by
  ext v
  change (tests F hF L j) v = 0 ↔ F v ∈ vanishingGerms d j
  rw [vanishing_iff_grid (hF v) L hL]
  exact ⟨fun h k hk w => congrFun h (⟨k,hk⟩,w),fun h => funext fun w => h _ w.1.isLt w.2⟩

include hF hL in
theorem rank_add_vanishing [FiniteDimensional ℂ Q] {ι : Type} [Fintype ι]
    (e : ι → Q) (he : Submodule.span ℂ (Set.range e) = ⊤) {A : Matrix (Tests k j) ι ℂ}
    (hA : ∀ w i, A w i = testRow F L w (e i)) :
    A.rank + finrank ℂ (vanishing F j) = finrank ℂ Q := by
  let T := tests F hF L j
  have hh : A.col = T ∘ e := funext fun i => funext fun w => hA w i
  change finrank ℂ A.mulVecLin.range + finrank ℂ (vanishing F j) = _
  rw [Matrix.range_mulVecLin,hh,Set.range_comp,← Submodule.map_span,he,Submodule.map_top,← ker_tests F hF L hL]
  exact T.finrank_range_add_finrank_ker

end
end ZilberPink.Coordinates.Jets
