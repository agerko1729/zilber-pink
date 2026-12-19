import ZilberPink.AdjointTraceTransport
import ZilberPink.AdjointTraceValues
import ZilberPink.AdjointTraceConjugator

/-!
# Finite sets of original traces under substitutions with finite moving trace orbit
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Arithmetic Set
noncomputable section

variable {X B : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) (f : ℚ_[2] →+* ℂ)

theorem mem_traceFiber_of_equal (a b : MulAut (M.LoopCompletion z))
    (he : matrixTrace (D.moving.variation.dyadicPi z) ∘ a =
      matrixTrace (D.moving.variation.dyadicPi z) ∘ b) (g : M.LoopCompletion z) :
    f (matrixTrace (V.dyadicPi z) (b g)) ∈
      ⋃₀ (D.traceFiber ((D.moving.variation.dyadicPi z (a g)).map f) '' D.E.bracketGroup) := by
  let W := D.moving.variation
  let e := b.symm.trans a
  have h (u : M.LoopCompletion z) : matrixTrace (W.dyadicPi z) (e u) = matrixTrace (W.dyadicPi z) u := by
    have h' := congrFun he (b.symm u)
    simpa only [Function.comp_apply,MulEquiv.apply_symm_apply,MulEquiv.trans_apply,e] using h'
  obtain ⟨P,hi,hp,hq⟩ := D.exists_moving_conjugator e h
  have hP : P.map f ∈ D.E.bracketGroup := by
    refine ⟨((Matrix.isUnit_iff_isUnit_det _).mp (hi.map f.mapMatrix)).ne_zero,
      (D.E.preservesBracket_iff _).mpr fun i => ?_⟩
    rw [D.E.bracketTest_map,(D.E.preservesBracket_iff _).mp hp,Matrix.map_zero _ f.map_zero]
  have hd := (W.rational_algebraicMonodromy z).det_ne (W.dyadicPi_mem_complex f (b g))
  refine ⟨_,⟨P.map f,hP,rfl⟩,_,V.dyadicPi_mem_complex f (b g),_,hd,?_,(D.acts_dyadicPi (b g)).map f,?_⟩
  · rw [← Matrix.map_mul,← Matrix.map_mul,hq,show e (b g) = a g from congrArg a (b.symm_apply_apply _)]
  exact (AddMonoidHom.map_trace f _).symm

theorem finite_original_values {α : B → MulAut (M.LoopCompletion z)}
    (hv : (traceOrbit α (matrixTrace (D.moving.variation.dyadicPi z))).Finite)
    (g : M.LoopCompletion z) : (range fun b => matrixTrace (V.dyadicPi z) (α b g)).Finite := by
  obtain ⟨f⟩ := padic_complex_embedding 2
  let W := D.moving.variation
  let I := traceOrbit α (matrixTrace (W.dyadicPi z))
  haveI : Finite I := hv.to_subtype
  choose a ha using fun i : I => i.property
  have hf := finite_iUnion fun i : I => D.finite_adjoint_values ((W.dyadicPi z (α (a i) g)).map f)
  refine (hf.preimage f.injective.injOn).subset ?_
  rintro _ ⟨b,rfl⟩
  let i : I := ⟨matrixTrace (W.dyadicPi z) ∘ α b,mem_range_self b⟩
  exact mem_iUnion.mpr ⟨i,D.mem_traceFiber_of_equal f _ _ (ha i) g⟩

end
end ZilberPink.Coordinates.Variation.MonodromySplit
