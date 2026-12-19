import ZilberPink.NegativeWeight
import ZilberPink.OrbitRank

/-!
# Invariant Lie algebras for the negative-weight projector

The conjugating matrices lie in the group. They need not be rational.
The arguments use the group laws and holomorphic arcs.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {r : ℕ}

theorem sandwich_entry (A C T : Mat r) (i j : Fin r) :
    sandwich A C T i j = ∑ k, (∑ t, A i t * T t k) * C k j := rfl

theorem sandwich_lie_of_mapsTo {S U : Set (Mat r)} {A C : Mat r}
    (hm : Set.MapsTo (sandwich A C) S U) (hAC : sandwich A C 1 = 1) :
    Set.MapsTo (sandwich A C) (lie S) (lie U) := by
  rintro x ⟨f, h0, hmem, hf⟩
  refine ⟨fun t => sandwich A C (f t), ?_, ?_, ?_⟩
  · exact (congrArg (sandwich A C) h0).trans hAC
  · exact hmem.mono (fun _ ht => hm ht)
  · intro i j
    simp only [sandwich_entry]
    constructor
    · refine Finset.analyticAt_fun_sum _ (fun k _ => ?_)
      apply AnalyticAt.mul _ analyticAt_const
      exact Finset.analyticAt_fun_sum _ (fun t _ => analyticAt_const.mul (hf t k).1)
    · apply HasDerivAt.deriv
      refine HasDerivAt.fun_sum (fun k _ => ?_)
      apply HasDerivAt.mul_const
      refine HasDerivAt.fun_sum (fun t _ => ?_)
      apply HasDerivAt.const_mul
      rw [← (hf t k).2]
      exact (hf t k).1.differentiableAt.hasDerivAt

theorem RationalGroup.sandwich_lie {S : Set (Mat r)} (hS : RationalGroup S)
    {A C : Mat r} (hA : A ∈ S) (hC : C ∈ S) (hAC : sandwich A C 1 = 1) :
    Set.MapsTo (sandwich A C) (lie S) (lie S) :=
  sandwich_lie_of_mapsTo (fun _ ht => hS.mul_mem _ (hS.mul_mem _ hA _ ht) _ hC) hAC

variable {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {S : Set (Mat r)}

theorem negative_ker (W : Weights a) (hB : B.det ≠ 0) :
    (negative w B W).ker = parabolicSpace a B := by
  ext T
  exact negative_zero w B W (isUnit_iff_ne_zero.mpr hB) T

theorem negative_mem (W : Weights a) (hB : B.det ≠ 0)
    (hS : RationalGroup S) (hT : hodgeTorus w a B ⊆ S)
    {X : Mat r} (hx : X ∈ lieSpace hS) : negative w B W X ∈ lieSpace hS := by
  rw [negative_apply]
  apply Submodule.sum_mem
  intro k _
  apply Submodule.smul_mem
  exact hS.sandwich_lie (hT (torusOperator_mem w a B hB (W.valid k)))
    (hT (torusOperator_mem w a B hB (inv_ne_zero (W.valid k))))
    (adjoint_one w a B (isUnit_iff_ne_zero.mpr hB) (W.valid k)) hx

variable {E : Type*} [TopologicalSpace E] {U : Set E} {H : E → Mat r}

/-- Continuity in a fixed marking. -/
def ContinuousTorus (w : ℤ) (a : Fin r → ℤ) (H : E → Mat r) (U : Set E) : Prop :=
  ∀ z : ℂ, z ≠ 0 → ∀ i j, ContinuousOn (fun x => torusOperator w a (H x) z i j) U

theorem negative_continuous (W : Weights a) (hc : ContinuousTorus w a H U)
    (T : Mat r) (i j : Fin r) : ContinuousOn (fun x => negative w (H x) W T i j) U := by
  simp only [negative_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    adjointAction, sandwich_entry]
  apply continuousOn_finsetSum
  intro k _
  apply ContinuousOn.mul continuousOn_const
  apply continuousOn_finsetSum
  intro l _
  apply ContinuousOn.mul _ (hc _ (inv_ne_zero (W.valid k)) _ _)
  exact continuousOn_finsetSum _ (fun t _ => (hc _ (W.valid k) _ _).mul continuousOn_const)

end ZilberPink.Coordinates
