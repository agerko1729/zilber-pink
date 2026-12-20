import ZilberPink.GaloisMarkAction
import ZilberPink.GaloisFunctionCharacter
import ZilberPink.ACGEmbedding
import ZilberPink.AADTrace

/-! Finiteness of the arithmetic dyadic character orbit is independent of the algebraic mark. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine Arithmetic Trace

variable {P : Finset ℂ} {x y : punctured P} {r s : ℕ} (V : Variation (model P) r)

theorem character_conj (x : punctured P) (a b : Completed x) :
    character V x (a*b*a⁻¹) = character V x b := by
  let t : Completed x →* Matrix (Fin r) (Fin r) ℚ_[2] := (V.dyadicPi (mark x)).comp (planeEquiv (mark x)).symm.toMonoidHom
  change (t (a*b*a⁻¹)).trace = (t b).trace
  rw [map_mul,map_mul,Matrix.trace_mul_comm,←mul_assoc,←map_mul,inv_mul_cancel,map_one,one_mul]

theorem character_change (γ : Path x y) (a : Completed x) :
    character V y (changeCompleted γ a) = character V x a := by
  obtain ⟨f⟩ := padic_complex_embedding 2
  refine completed_ext ((continuous_character V y).comp (completedMap_continuous (changeLoops γ)))
    (continuous_character V x) ?_ a
  intro g
  apply f.injective
  simp only [comp_apply,completedMap_eta,character_eta]
  obtain ⟨δ,hδ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk δ) = g at hδ
  subst g
  change (V.transportChange ((γ.symm.trans (δ.trans γ)).map (classicalLine P).continuous)).l.trace =
    (V.transportChange (δ.map (classicalLine P).continuous)).l.trace
  rw [Path.map_trans,Path.map_trans,←Path.map_symm,V.transportChange_trans_mul,V.transportChange_trans_mul,
    V.transportChange_symm,RationalChange.mul_l,RationalChange.mul_l,Matrix.trace_mul_comm,←mul_assoc,
    ←RationalChange.mul_l,inv_mul_cancel]
  exact congrArg Matrix.trace (one_mul _)

theorem character_eq {W : Variation (model P) s} (he : V.EqualLoopTraces W) (x : punctured P) :
    character V x = character W x := by
  obtain ⟨f⟩ := padic_complex_embedding 2
  apply funext
  refine completed_ext (continuous_character V _) (continuous_character W _) ?_
  intro g
  apply f.injective
  rw [character_eta,character_eta]
  obtain ⟨δ,hδ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk δ) = g at hδ
  rw [←hδ,V.loopMatrices_path,W.loopMatrices_path]
  exact he (mark x) _

theorem stable_character_change (h : Stable (character V x)) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hx : IsAlgebraic ℚ x.val) (y : punctured P) : Stable (character V y) := by
  letI := pathConnected_punctured P
  let γ := PathConnectedSpace.somePath x y
  exact h.change γ hp hx (character_conj V y) (character_change V γ)

theorem finite_character_iff (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : IsAlgebraic ℚ x.val) (hy : IsAlgebraic ℚ y.val) :
    (traceOrbit (AffineLine.galoisAction hp (x:=mark x) hx) (matrixTrace (V.dyadicPi (mark x)))).Finite ↔
    (traceOrbit (AffineLine.galoisAction hp (x:=mark y) hy) (matrixTrace (V.dyadicPi (mark y)))).Finite := by
  rw [←stable_character_iff V x hp hx,←stable_character_iff V y hp hy]
  exact ⟨fun h => stable_character_change V h hp hx y,fun h => stable_character_change V h hp hy x⟩

end
end ZilberPink.RiemannCover
