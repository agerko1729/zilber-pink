import ZilberPink.RelativeLineIndex
import ZilberPink.RelativeLineOrbit
import ZilberPink.RelativeLineInduction
import ZilberPink.SpreadExtension

/-!
# Finite character orbits under dominant pullback

Semisimplicity on the source controls the ambiguity of
extending a restricted character across a subgroup of
finite index. Dominance implies the required index bound
on classical loops.
-/

namespace ZilberPink.Coordinates

open Set Function Arithmetic ProjectiveModel
noncomputable section

private theorem semisimple_twist {A : ModelObj} {r : ℕ} (V : Variation A.M r) (z : A.X)
    (g : MulAut (A.M.Loops z)) :
    (matrixRep ((V.piMatrices (A.M.point z)).comp g.toMonoidHom)).IsSemisimpleRepresentation := by
  haveI := V.semisimple_monodromy A.smooth z
  let ρ := (V.piMatrices (A.M.point z)).comp g.toMonoidHom
  obtain ⟨R,hR⟩ := V.exists_integral_monodromy_matrices z
  have he : range ρ = range (V.monodromyMatrices z) := calc
    _ = range (V.piMatrices (A.M.point z)) := g.surjective.range_comp _
    _ = range (fun i => (V.integerPiMatrices z i).map (Int.castRingHom ℂ)) :=
      congrArg range (funext fun i => (V.integerPiMatrices_cast z i).symm)
    _ = range (fun j => (R j).map (Int.castRingHom ℂ)) := V.integerPi_cast_range z ℂ R hR
    _ = _ := congrArg range (funext hR)
  have hs : spanAlgebra (matrixRep ρ) = spanAlgebra (matrixRep (V.monodromyMatrices z)) := by
    apply Subalgebra.toSubmodule_injective
    rw [spanAlgebra_eq,spanAlgebra_eq]
    let t : Mat r → Module.End ℂ (Vec r) := Matrix.toLinAlgEquiv'
    change Submodule.span ℂ (range (t ∘ ρ)) = Submodule.span ℂ (range (t ∘ V.monodromyMatrices z))
    rw [range_comp,range_comp,he]
  apply (semisimple_spanAlgebra_iff (matrixRep ρ)).mpr
  rw [hs]
  exact semisimple_spanAlgebra _

namespace FaithfulSpread

variable {A B : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    {z : A.X} (D : FaithfulSpread A z) (E : FaithfulSpread B (f z)) {r : ℕ} (V : Variation B.M r)

theorem finiteTraceOrbit_pull (h : E.FiniteTraceOrbit V) : D.FiniteTraceOrbit (V.pullback hf) := by
  apply (D.finite_iff_complex _).mpr
  rw [V.piMatrices_pullback]
  exact hasFiniteOrbit_of_pull hf D E _ ((E.finite_iff_complex V).mp h)

private theorem Comparison.descend (H : Comparison (f := f) D E) (hi : (hf.loops z).range.FiniteIndex)
    (h : D.FiniteTraceOrbit (V.pullback hf)) : E.FiniteTraceOrbit V := by
  apply (E.finite_iff_complex V).mpr
  apply (finite_traceOrbit_iff_pull _ _ H.totalMap (H.finiteIndex hf hi)).mpr
  let W := V.pullback hf
  let σ (a : D.total) := (V.piMatrices (B.M.point (f z))).comp (E.splitExact.conjugation (H.totalMap a)).toMonoidHom
  have he (a : D.total) : (σ a).comp (hf.loops z) =
      (W.piMatrices (A.M.point z)).comp (D.splitExact.conjugation a).toMonoidHom := by
    rw [show W = V.pullback hf from rfl,V.piMatrices_pullback]
    exact MonoidHom.ext fun u => congrArg (V.piMatrices (B.M.point (f z))) (H.intertwines hf a u).symm
  refine finite_extended_characters (hf.loops z) hi σ (fun a => ?_) ?_
  · rw [he]
    exact semisimple_twist W z _
  simp only [he]
  exact (D.finite_iff_complex W).mp h

theorem finiteTraceOrbit_iff_finiteIndex (hi : (hf.loops z).range.FiniteIndex) :
    D.FiniteTraceOrbit (V.pullback hf) ↔ E.FiniteTraceOrbit V := by
  refine ⟨fun h => ?_,finiteTraceOrbit_pull hf D E V⟩
  obtain ⟨L,_,⟨k⟩⟩ := common_comparison hf D E
  exact Comparison.descend hf L E V k hi ((D.finiteTraceOrbit_iff L _).mp h)

theorem finiteTraceOrbit_iff_dominant (hd : DenseRange f) :
    D.FiniteTraceOrbit (V.pullback hf) ↔ E.FiniteTraceOrbit V :=
  finiteTraceOrbit_iff_finiteIndex hf D E V (hf.finiteIndex_of_denseRange hd (A.M.point z))

end FaithfulSpread
end
end ZilberPink.Coordinates
