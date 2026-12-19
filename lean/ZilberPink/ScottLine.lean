import ZilberPink.FrickeProjection
import ZilberPink.NFMonodromy

/-!
# The moving adjoint on the Galois semidirect product of a punctured line
-/

namespace ZilberPink.Coordinates.AffineLine

open Set Function RiemannCover ZilberPink.Arithmetic Trace
noncomputable section

variable {P : Finset ℂ} {x : Space P} {r : ℕ}
    (hP : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : IsAlgebraic ℚ (planePoint x).val)
    {V : Variation (model P) r} (D : V.MonodromySplit (smooth P) x)

/-- The same adjoint condition as for a projected curve, for the action on the line itself. -/
def HasAdjoint : Prop :=
  let α := galoisAction hP hx
  let σ := CurveAction.geometricRep α (D.moving.variation.dyadicPi x)
  ∃ H : Subgroup (CurveAction.Total α), CurveAction.kernel α ≤ H ∧ H.FiniteIndex ∧
    IsOpen (H : Set (CurveAction.Total α)) ∧
    ∃ A : D.AdjointExtension (insideRep σ H), (∀ C : D.AdjointExtension (insideRep σ H), C = A) ∧
      (∀ v, Continuous (fun g => A.action g v)) ∧
      (∀ g, InClosure ℚ_[2] (range σ) (A.matrixAction g)) ∧
      ∃ L : Submodule ℤ_[2] (Fin D.s → ℚ_[2]), L.FG ∧ Submodule.span ℚ_[2] (L : Set (Fin D.s → ℚ_[2])) = ⊤ ∧
        ∀ g v, v ∈ L → A.action g v ∈ L

private theorem continuous_galoisAction_product :
    Continuous (fun p : galoisGroup (planePoint x) × (model P).LoopCompletion x => galoisAction hP hx p.1 p.2) := by
  let F := fun p : galoisGroup (planePoint x) × (model P).LoopCompletion x => (p.1,planeEquiv x p.2)
  have hf : Continuous F := continuous_fst.prodMk ((planeEquiv_continuous x).comp continuous_snd)
  have ht := (RiemannCover.continuous_galoisAction hP hx).comp hf
  refine ((planeEquiv_symm_continuous x).comp ht).congr fun p => ?_
  change (planeEquiv x).symm (RiemannCover.galoisAction hP hx p.1 (planeEquiv x p.2)) = _
  rw [← galoisAction_plane,MulEquiv.symm_apply_apply]

theorem hasAdjoint_iff :
    HasAdjoint hP hx D ↔ (traceOrbit (galoisAction hP hx) (matrixTrace (D.moving.variation.dyadicPi x))).Finite := by
  let α := galoisAction hP hx
  haveI := CurveAction.topological α (continuous_galoisAction_product hP hx)
  let W := D.moving.variation
  let σ := CurveAction.geometricRep α (W.dyadicPi x)
  let e := CurveAction.leftEquiv α
  obtain ⟨R,hR⟩ := W.exists_integral_monodromy_matrices x
  have he : range σ = closure (range fun j => (R j).map (Int.castRingHom ℚ_[2])) := by
    change range (W.dyadicPi x ∘ e) = _
    rw [range_comp,e.surjective.range_eq,image_univ,Variation.dyadicPi,Trace.range_dyadic,
      W.integerPi_cast_range _ ℚ_[2] R hR]
  have hσ : Continuous σ := (Trace.dyadic_continuous _).comp (CurveAction.continuous_leftEquiv α)
  exact (D.padic_orbit_iff_geometric R hR σ hσ (subset_closure.trans he.symm.subset) he.subset).symm.trans
    (CurveAction.finite_conj_iff α (W.dyadicPi x))

theorem hasAdjoint_of_finiteTrace (h : (traceOrbit (galoisAction hP hx) (matrixTrace (V.dyadicPi x))).Finite) :
    HasAdjoint hP hx D :=
  (hasAdjoint_iff hP hx D).mpr (D.finite_dyadic_moving h)

theorem exists_arithmeticAdjoint_of_finiteTrace
    (h : (traceOrbit (galoisAction hP hx) (matrixTrace (V.dyadicPi x))).Finite) :
    ∃ D : V.MonodromySplit (smooth P) x, HasAdjoint hP hx D := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth (smooth P) x
  exact ⟨D,hasAdjoint_of_finiteTrace hP hx D h⟩

end
end ZilberPink.Coordinates.AffineLine
