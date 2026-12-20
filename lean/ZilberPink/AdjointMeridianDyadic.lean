import ZilberPink.AdjointMeridianRank
import ZilberPink.AdjointMeridianSubstitution
import ZilberPink.AdjointMeridianCountable
import ZilberPink.GroupRigidityArithmetic
import ZilberPink.AdjointTraceCriterion
import ZilberPink.WeilResidueLineTest

/-! Scott equality on the moving system gives a finite Galois orbit of the actual dyadic character. -/

namespace ZilberPink.GroupRigidity

open Set Filter Function Matrix Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open Trace Arithmetic AffineLine RiemannCover.Inertia
variable {P : Finset ℂ} {x : Space P} {n : ℕ} {V : Variation (model P) r}
    (D : V.MonodromySplit (smooth P) x) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hx : IsAlgebraic ℚ (planePoint x).val) (b : MeridianCircuit (planePoint x) n)

theorem algebraic_dyadic_trace
    (hr : ∑ i, (D.moving.variation.loopMatrices (classicalLine P) (planePoint x) (b.loop i) - 1).rank ≤ 2*D.s)
    (f : ℚ_[2] →+* ℂ) (g : RiemannCover.galoisGroup (planePoint x)) (t : (model P).Loops x) :
    IsAlgebraic ℚ (f (matrixTrace (D.moving.variation.dyadicPi x) (galoisAction hp hx g (eta _ t)))) := by
  let W := D.moving.variation
  obtain ⟨e,he⟩ := b.permutes (RiemannCover.extension g)
  have hd (i) : Meridian ((b.place i).conjugate (RiemannCover.extension g).val) (planeLoops x (circuitLoop b (e i))) :=
    (he i).symm ▸ circuitLoop_meridian b (e i)
  have hπ (i) : W.piMatrices ((model P).point x) (circuitLoop b i) =
      W.loopMatrices (classicalLine P) (planePoint x) (b.loop i) := by
    rw [←planeLoops_matrix]
    apply congrArg
    exact (MulEquiv.ofBijective (planeLoops x) (planeLoops_bijective x)).apply_symm_apply _
  apply algebraic_trace_dyadic D _ (galoisAction_apply_continuous hp hx g) f (modelCircuit b) ?_ ?_ t
  · calc
      _ ≤ ∑ i, (W.piMatrices ((model P).point x) (circuitLoop b (e i)) - 1).rank :=
        Finset.sum_le_sum fun i _ => rank_of_meridian W f hp hx g (circuitLoop_meridian b i) (hd i)
      _ = ∑ i, (W.piMatrices ((model P).point x) (circuitLoop b i) - 1).rank :=
        Equiv.sum_comp e (fun i => (W.piMatrices ((model P).point x) (circuitLoop b i) - 1).rank)
      _ ≤ _ := by simpa only [hπ] using hr
  intro i
  obtain ⟨k,hk,hu⟩ := dyadic_meridian_power W (hd i)
  exact ⟨k,hk,(meridian_power_and_codim W hp hx g (circuitLoop_meridian b i) (hd i) hu).1⟩

theorem finite_traceOrbit_of_algebraic (f : ℚ_[2] →+* ℂ)
    (h : ∀ g t, IsAlgebraic ℚ (f (matrixTrace (V.dyadicPi x) (galoisAction hp hx g (eta _ t))))) :
    (traceOrbit (galoisAction hp hx) (matrixTrace (V.dyadicPi x))).Finite := by
  letI : IsAlgClosure ℚ RiemannCover.Kbar := algebraicClosure.isAlgClosure ℚ ℂ
  letI : IsGalois ℚ RiemannCover.Kbar := ⟨⟩
  letI := RiemannCover.compactSpace_galoisGroup hp hx
  refine finite_dyadic_of_countable V (smooth P) (galoisAction hp hx)
    (galoisAction_apply_continuous hp hx) (galoisAction_continuous hp hx) fun t => ?_
  have hc : {y : ℂ | IsAlgebraic ℚ y}.Countable := by
    refine (countable_iUnion fun i => (HeightBox.scalars_finite i).countable).mono fun y hy => ?_
    exact mem_iUnion.mpr ((HeightBox.exists_scalars_iff _).mpr hy)
  refine (hc.preimage f.injective).mono ?_
  rintro _ ⟨g,rfl⟩
  exact h g t

theorem finite_traceOrbit
    (hr : ∑ i, (D.moving.variation.loopMatrices (classicalLine P) (planePoint x) (b.loop i) - 1).rank ≤ 2*D.s) :
    (traceOrbit (galoisAction hp hx) (matrixTrace (V.dyadicPi x))).Finite := by
  apply (D.finite_dyadic_moving_iff (galoisAction_apply_continuous hp hx)).mp
  obtain ⟨f⟩ := padic_complex_embedding 2
  exact finite_traceOrbit_of_algebraic hp hx f (algebraic_dyadic_trace D hp hx b hr f)

theorem arithmetic_and_adjoint
    (hr : ∑ i, (D.moving.variation.loopMatrices (classicalLine P) (planePoint x) (b.loop i) - 1).rank ≤ 2*D.s) :
    Fuchsian.ArithmeticConnection V ∧ HasAdjoint hp hx D :=
  ⟨arithmeticConnection b D hp hx hr,(hasAdjoint_iff_finiteTrace hp hx D).mpr (finite_traceOrbit D hp hx b hr)⟩

end
end ZilberPink.GroupRigidity
