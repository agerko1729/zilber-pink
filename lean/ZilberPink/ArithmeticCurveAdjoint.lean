import ZilberPink.CurveSemidirectOrbit
import ZilberPink.ArithmeticLineTransfer
import ZilberPink.AAIOvergroup

/-!
# Geometric adjoint extension on the split group of a pointed arithmetic curve
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.CurveProjection.Arithmetic

open RiemannCover ZilberPink.Arithmetic Trace

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)

variable {V : Variation M r} {hs : M.Smooth} (D : V.MonodromySplit hs x)

abbrev total := CurveAction.Total (hG.galoisAction hx)
abbrev geometric := CurveAction.kernel (hG.galoisAction hx)
abbrev geometricRep := CurveAction.geometricRep (hG.galoisAction hx) (D.moving.variation.dyadicPi x)

def HasAdjoint : Prop :=
  let σ := hG.geometricRep hx D
  ∃ H : Subgroup (hG.total hx), hG.geometric hx ≤ H ∧ H.FiniteIndex ∧ IsOpen (H : Set (hG.total hx)) ∧
    ∃ A : D.AdjointExtension (insideRep σ H), (∀ C : D.AdjointExtension (insideRep σ H), C = A) ∧
      (∀ v, Continuous (fun g => A.action g v)) ∧
      (∀ g, InClosure ℚ_[2] (range σ) (A.matrixAction g)) ∧
      ∃ L : Submodule ℤ_[2] (Fin D.s → ℚ_[2]), L.FG ∧ Submodule.span ℚ_[2] (L : Set (Fin D.s → ℚ_[2])) = ⊤ ∧
        ∀ g v, v ∈ L → A.action g v ∈ L

theorem hasAdjoint_iff : hG.HasAdjoint hx D ↔ hG.FiniteTrace hx D.moving.variation := by
  let α := hG.galoisAction hx
  haveI := CurveAction.topological α (hG.continuous_galoisAction hx)
  let W := D.moving.variation
  let σ := hG.geometricRep hx D
  let e := CurveAction.leftEquiv α
  obtain ⟨R,hR⟩ := W.exists_integral_monodromy_matrices x
  have he : range σ = closure (range fun j => (R j).map (Int.castRingHom ℚ_[2])) := by
    change range (W.dyadicPi x ∘ e) = _
    rw [range_comp,e.surjective.range_eq,image_univ,Variation.dyadicPi,Trace.range_dyadic,
      W.integerPi_cast_range _ ℚ_[2] R hR]
  have hσ : Continuous σ := (Trace.dyadic_continuous _).comp (CurveAction.continuous_leftEquiv α)
  exact (D.padic_orbit_iff_geometric R hR σ hσ (subset_closure.trans he.symm.subset) he.subset).symm.trans
    (CurveAction.finite_conj_iff α (W.dyadicPi x))

theorem hasAdjoint_of_push {q : ℕ} (C : DirectImage.Charts G.regular q)
    (hf : (traceOrbit (hG.lineAction hx) (matrixTrace ((C.push D.moving.variation).dyadicPi (G.f x)))).Finite) :
    hG.HasAdjoint hx D :=
  (hG.hasAdjoint_iff hx D).mpr (hG.finiteTrace_of_push hx hs C D.moving.variation hf)

end ProjectiveModel.CurveProjection.Arithmetic

end
end ZilberPink.Coordinates
