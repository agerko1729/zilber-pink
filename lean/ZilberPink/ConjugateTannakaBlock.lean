import ZilberPink.ConjugateTannakaSystem
import ZilberPink.ConjugateClosureSum

/-!
# Simultaneous conjugation of a pair of integral systems
-/

namespace ZilberPink.Fuchsian.IntegralSystem

open Matrix Coordinates PathCover Infinitesimal Set Filter HodgeSum
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {x : punctured P} {r s : ℕ} (S : IntegralSystem x r) (T : IntegralSystem x s)
local notation "G" => FundamentalGroup (punctured P) x

private theorem analytic_block {A : ℂ → Mat r} {B : ℂ → Mat s} {p : ℂ}
    (ha : AnalyticAt ℂ A p) (hb : AnalyticAt ℂ B p) : AnalyticAt ℂ (fun t => block (A t) (B t)) p := by
  let L : Mat r × Mat s →ₗ[ℂ] Mat (r+s) :=
    { toFun := fun u => block u.1 u.2
      map_add' := by
        intro u v
        ext i j
        induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp
      map_smul' := by
        intro c u
        ext i j
        induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp }
  exact (L.toContinuousLinearMap.analyticAt _).comp (ha.prod hb)

private theorem return_block {A : ℂ → Mat r} {B : ℂ → Mat s} {L : Mat r} {N : Mat s}
    (ha : AnalyticOnNhd ℂ A (punctured P)) (hb : AnalyticOnNhd ℂ B (punctured P))
    (hL : L.det ≠ 0) (hN : N.det ≠ 0) (γ : Path x x) :
    returnMatrix (fun t => block (A t) (B t)) γ (block L N) = block (returnMatrix A γ L) (returnMatrix B γ N) := by
  obtain ⟨u,hu,h₀,_⟩ := (linearTable ha).transport.continuation γ L
  obtain ⟨v,hv,h₁,_⟩ := (linearTable hb).transport.continuation γ N
  have hi : Along (LinearAt (fun t => block (A t) (B t))) γ (fun t => block (u t) (v t)) := by
    intro t
    obtain ⟨U,hU,he⟩ := hu t
    obtain ⟨V,hV,hf⟩ := hv t
    refine ⟨fun y => block (U y) (V y),?_,(he.and hf).mono fun k h => congrArg₂ block h.1 h.2⟩
    filter_upwards [hU,hV] with z ha hb
    unfold LinearAt
    rw [block_mul]
    apply hasDerivAt_mat
    intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp only [block_ll,block_lr,block_rl,block_rr]
    · exact hasDerivAt_entry ha _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_entry hb _ _
  rw [returnMatrix_eq (fun t => analytic_block (ha _ (γ t).property) (hb _ (γ t).property)) hi (congrArg₂ block h₀ h₁),
    returnMatrix_eq (fun t => ha _ (γ t).property) hu h₀,returnMatrix_eq (fun t => hb _ (γ t).property) hv h₁,
    block_inv hL hN,block_mul]

private theorem conjugate_block (σ : ArithmeticAut) :
    conjugate σ (fun t => block (S.A t) (T.A t)) = fun t => block (conjugate σ S.A t) (conjugate σ T.A t) :=
  funext fun _ => block_map _ _ σ.toRingHom

def plus : IntegralSystem x (r+s) where
  A := fun t => block (S.A t) (T.A t)
  L := block S.L T.L
  det := by rw [block_det];exact mul_ne_zero S.det T.det
  analytic := fun _ h => analytic_block (S.analytic _ h) (T.analytic _ h)
  acted σ := by rw [conjugate_block];exact fun _ h => analytic_block (S.acted σ _ h) (T.acted σ _ h)
  ends := S.ends.directSum T.ends
  integral γ i j := by
    rw [return_block S.analytic T.analytic S.det T.det γ]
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
  exact return_block S.analytic T.analytic S.det T.det γ

theorem plus_acted (σ : ArithmeticAut) (g : G) :
    (S.plus T).actedRep σ g = block (S.actedRep σ g) (T.actedRep σ g) := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  subst g
  simp only [actedRep,returnRep_loop]
  rw [show (S.plus T).A = fun t => block (S.A t) (T.A t) from rfl,conjugate_block,
    show σ.toRingHom.mapMatrix (S.plus T).L = block (σ.toRingHom.mapMatrix S.L) (σ.toRingHom.mapMatrix T.L) from block_map _ _ _]
  exact return_block (S.acted σ) (T.acted σ) (S.map_det σ) (T.map_det σ) γ

alias analytic_diagonal := analytic_block
alias return_diagonal := return_block

end
end ZilberPink.Fuchsian.IntegralSystem
