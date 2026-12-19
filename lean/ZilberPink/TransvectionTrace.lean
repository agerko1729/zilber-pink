import ZilberPink.AADTrace
import ZilberPink.TannakianTransport
import ZilberPink.ScottOrdinary

/-!
# Trace orbits for the direct sum of two integral systems
-/

namespace ZilberPink.Coordinates.Variation

open Set Trace Arithmetic HodgeSum
noncomputable section

variable {X B : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (W : Variation M s) (hw : V.weight = W.weight) (x : X)

theorem dyadic_directSum_trace :
    matrixTrace ((V.directSum W hw).dyadicPi x) = matrixTrace (V.dyadicPi x) + matrixTrace (W.dyadicPi x) := by
  let U := V.directSum W hw
  apply (dense_eta _).equalizer (U.continuous_matrixTrace x) ((V.continuous_matrixTrace x).add (W.continuous_matrixTrace x))
  funext g
  obtain ⟨f⟩ := padic_complex_embedding 2
  apply f.injective
  change f (U.dyadicPi x (eta _ g)).trace = f ((V.dyadicPi x (eta _ g)).trace + (W.dyadicPi x (eta _ g)).trace)
  simp only [map_add,AddMonoidHom.map_trace,map_dyadicPi_eta]
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  subst g
  change (U.transportChange γ).l.trace = (V.transportChange γ).l.trace + (W.transportChange γ).l.trace
  rw [V.directSum_transport,trace_block]

theorem finite_dyadic_of_directSum {α : B → MulAut (M.LoopCompletion x)}
    (hv : (traceOrbit α (matrixTrace (V.dyadicPi x))).Finite)
    (hw' : (traceOrbit α (matrixTrace (W.dyadicPi x))).Finite) :
    (traceOrbit α (matrixTrace ((V.directSum W hw).dyadicPi x))).Finite := by
  rw [dyadic_directSum_trace]
  refine ((hv.prod hw').image (fun p => p.1+p.2)).subset ?_
  rintro _ ⟨b,rfl⟩
  exact ⟨(_, _), ⟨mem_range_self b,mem_range_self b⟩,rfl⟩

end
end ZilberPink.Coordinates.Variation
