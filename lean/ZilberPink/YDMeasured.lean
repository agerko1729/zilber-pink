import ZilberPink.YDFlux
import ZilberPink.YDLiftedMean
import ZilberPink.YDLiftedPath
import ZilberPink.Energy.Upper

/-!
# Measured chains on a covering

On each disk assume the local Lipschitz bound for log energy,
comparison of the coordinate Dirichlet integral with the surface
integral, and the cutoff plateau up to energy 4E.
-/

namespace ZilberPink.Energy

open MeasureTheory Set

noncomputable section

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] {U : Set ℂ} {π : Ω → U}

namespace DiskLift

variable {D : Disk}

structure Control (L : DiskLift π D) (S : SurfaceEnergy Ω) (E : ℝ) : Prop where
  regular : ∃ K : NNReal, LipschitzOnWith K (S.logEnergy ∘ L.lift) D.region ∧
    (K : ℝ) * D.radius ≤ Real.log 2 / 8
  dirichlet : (∫ z in D.region, ‖fderiv ℝ (S.logEnergy ∘ L.lift) z‖^2) ≤
    ∫ x in L.region, S.gradSq x ∂S.mu
  plateau : ∀ x ∈ L.region, S.e x ≤ 4 * E → S.test x = 1

theorem Control.osc {L : DiskLift π D} {S : SurfaceEnergy Ω} {E : ℝ} (h : L.Control S E)
    {x : Ω} (hx : x ∈ L.region) :
    |S.logEnergy x - S.logEnergy (L.lift D.center)| ≤ Real.log 2 / 8 := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨K,hK,hb⟩ := h.regular
  have hd := hK.dist_le_mul z hz D.center (Metric.mem_closedBall_self D.pos.le)
  rw [Real.dist_eq] at hd
  exact hd.trans ((mul_le_mul_of_nonneg_left hz K.coe_nonneg).trans hb)

end DiskLift

namespace PathDisks

variable [BorelSpace Ω] [T2Space Ω] {s t u v : ℝ} {A : PathDisks s t}
  {γ : ℝ → Ω} {S : SurfaceEnergy Ω} {E : ℝ}

def Lifted.measuredChain (C : A.Lifted π γ u v)
    (h : ∀ i ≤ C.last, (C.chart i).Control S E)
    (h₀ : S.e (γ u) = E) (h₁ : S.e (γ v) = 2 * E)
    (hb : ∀ z ∈ Icc u v, S.e (γ z) ∈ Icc E (2 * E)) : MeasuredChain Ω E 16 8 := by
  have hE : 0 < E := h₀ ▸ S.pos (γ u)
  have hm (i : ℕ) := (C.chart i).compact.isClosed.measurableSet
  have ho (i : ℕ) (hi : i ≤ C.last) (x : Ω) (hx : x ∈ (C.chart i).region) :
      |S.logEnergy x - S.logEnergy (γ (C.time i))| ≤ Real.log 2 / 8 := by
    rw [← C.center i]
    exact (h i hi).osc hx
  have hband (i : ℕ) (hi : i ≤ C.last) (x : Ω) (hx : x ∈ (C.chart i).region) :
      E / 2 ≤ S.e x ∧ S.e x ≤ 4 * E :=
    in_band hE (S.pos x) (hb _ (C.mem i)).1 (hb _ (C.mem i)).2 (ho i hi x hx)
  refine {
    last := C.last
    mu := S.mu
    lap := S.lap
    test := S.test
    e := S.e
    gradSq := S.gradSq
    disk := fun i => (C.chart i).region
    centerEnergy := fun i => S.e (γ (C.time i))
    nu := fun i => (C.chart i).prob
    lens := fun i => (C.chart i).lens (E := A.D (C.time (i+1)))
    test_int := S.test_int
    test_nn := S.test_nn
    test_one := fun i hi x hx => (h i hi).plateau x hx (hband i hi x hx).2
    measurable := fun i _ => hm i
    pos := fun _ _ x _ => S.pos x
    start := by rw [C.start,h₀]
    finish := by rw [C.finish,h₁]
    centers := fun i _ => hb _ (C.mem i)
    osc := ho
    grad_nn := S.grad_nn
    grad_int := fun i hi => S.local_integrable (hm i) (C.chart i).compact hE (hband i hi)
    flux_int := fun i _ => (S.local_flux (hm i) (C.chart i).compact).1
    flux_bound := fun i _ => (S.local_flux (hm i) (C.chart i).compact).2
    prob := fun _ _ => inferInstance
    probLens := fun _ _ => inferInstance
    carried := fun i _ => (C.chart i).carried
    avg_int := ?_
    overlap := fun i hi => (C.chart i).overlap (C.chart (i+1)) (C.next i hi) (C.overlap i hi)
    poincare := ?_ }
  · intro i hi
    obtain ⟨_,hc,_⟩ := (h i hi).regular
    exact (C.chart i).integrable S.log_meas hc.continuousOn
  · intro i hi
    obtain ⟨_,hc,_⟩ := (h i hi).regular
    exact ((C.chart i).poincare S.log_meas hc).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h i hi).dirichlet) (by norm_num))

/-- The conclusion supplies the measured subarc in the character lifting criterion. -/
theorem chain_of_subarc (A : PathDisks s t) (hc : IsCoveringMap π)
    (hs : s ≤ u) (hu : u ≤ v) (ht : v ≤ t) (hγ : ContinuousOn γ (Icc u v))
    (hπ : ∀ a ∈ Icc u v, (π (γ a)).val = (A.D a).center)
    (hm : ∀ a ∈ Icc u v, (A.D a).region ⊆ U)
    (h : ∀ a ∈ Icc u v, ∀ L : DiskLift π (A.D a), L.lift (A.D a).center = γ a → L.Control S E)
    (h₀ : S.e (γ u) = E) (h₁ : S.e (γ v) = 2 * E)
    (hb : ∀ a ∈ Icc u v, S.e (γ a) ∈ Icc E (2 * E))
    {N D T X B V L : ℝ} (hn : 3 * A.cost t + 2 ≤ N)
    (hcut : Nonempty (CutoffEstimate Ω D T X B V L (∫ y, S.test y ∂S.lap))) :
    ∃ w : MeasuredChain Ω E 16 8, (w.last + 1 : ℕ) ≤ N ∧
      Nonempty (CutoffEstimate Ω D T X B V L (∫ y, w.test y ∂w.lap)) := by
  obtain ⟨C⟩ := A.exists_lifted hc hs hu ht hγ hπ hm
  let w := C.measuredChain (fun i _ => h _ (C.mem i) (C.chart i) (C.center i)) h₀ h₁ hb
  refine ⟨w, ?_,hcut⟩
  change (↑(C.last+1) : ℝ) ≤ N
  simpa only [Nat.cast_add,Nat.cast_one] using C.count.trans hn

end PathDisks
end
end ZilberPink.Energy
