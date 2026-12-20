import ZilberPink.TensorMotionSystem
import ZilberPink.ConjugateTannakaBlock
import ZilberPink.ConjugateClosureSum

/-!
# Combining returns for integral systems even with different weights
-/

namespace ZilberPink.Fuchsian.MovingSystem

open Matrix Coordinates PathCover Infinitesimal Set Filter HodgeSum
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {x : punctured P} {r s : ℕ} (S : MovingSystem x r) (T : MovingSystem x s)
local notation "G" => FundamentalGroup (punctured P) x

private theorem conjugate_block (σ : ArithmeticAut) :
    conjugate σ (fun t => block (S.A t) (T.A t)) = fun t => block (conjugate σ S.A t) (conjugate σ T.A t) :=
  funext fun _ => block_map _ _ σ.toRingHom

def plus : MovingSystem x (r+s) where
  A := fun t => block (S.A t) (T.A t)
  L := block S.L T.L
  det := by rw [block_det];exact mul_ne_zero S.det T.det
  analytic := fun _ h => IntegralSystem.analytic_diagonal (S.analytic _ h) (T.analytic _ h)
  acted σ := by rw [conjugate_block];exact fun _ h => IntegralSystem.analytic_diagonal (S.acted σ _ h) (T.acted σ _ h)
  ends := S.ends.directSum T.ends
  integral γ i j := by
    rw [IntegralSystem.return_diagonal S.analytic T.analytic S.det T.det γ]
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp only [block_ll,block_lr,block_rl,block_rr]
    · exact S.integral γ _ _
    · exact ⟨0,Int.cast_zero⟩
    · exact ⟨0,Int.cast_zero⟩
    · exact T.integral γ _ _

theorem plus_betti (g : G) : (S.plus T).betti g = block (S.betti g) (T.betti g) := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  subst g
  simp only [betti,returnRep_loop]
  exact IntegralSystem.return_diagonal S.analytic T.analytic S.det T.det γ

theorem plus_acted (a : AdjointMotion.Transport x) (g : G) :
    (S.plus T).actedRep a g = block (S.actedRep a g) (T.actedRep a g) := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective (a.e.loops g).toPath
  change FundamentalGroup.fromPath (.mk γ) = a.e.loops g at hγ
  let σ := a.σ
  change returnRep ((S.plus T).acted σ) a.y ((S.plus T).map_det σ) (a.e.loops g) =
    block (returnRep (S.acted σ) a.y (S.map_det σ) (a.e.loops g)) (returnRep (T.acted σ) a.y (T.map_det σ) (a.e.loops g))
  rw [←hγ,returnRep_loop,returnRep_loop,returnRep_loop]
  rw [show (S.plus T).A = fun t => block (S.A t) (T.A t) from rfl,conjugate_block,
    show σ.toRingHom.mapMatrix (S.plus T).L = block (σ.toRingHom.mapMatrix S.L) (σ.toRingHom.mapMatrix T.L) from block_map _ _ _]
  exact IntegralSystem.return_diagonal (S.acted σ) (T.acted σ) (S.map_det σ) (T.map_det σ) γ

end
end ZilberPink.Fuchsian.MovingSystem
