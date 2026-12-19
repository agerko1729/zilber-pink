import ZilberPink.LocalBranchMinor
import ZilberPink.SheetEquations
import ZilberPink.CompactArcs

/-! # Analytic equations for minor orders in a holomorphic family -/

namespace ZilberPink.ComplexGerms.LocalBranch

open Coordinates Function Filter Set
open scoped Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {x : E} {d k m n : ℕ}

theorem deep_zerosAt {f : E × F → ℂ} (hf : AnalyticAt ℂ f (x,0)) (m : ℕ) :
    ZerosAt {y | Deep m (fun t => f (y,t))} x := by
  classical
  obtain ⟨T,hT⟩ := finite_lines F m
  have hz (v : T) : ZerosAt {y | (m:ℕ∞) ≤ analyticOrderAt (fun z : ℂ => f (y,z • v.val)) 0} x := by
    let A := fun t : E × ℂ => (t.1,t.2 • v.val)
    have hA : AnalyticAt ℂ A (x,0) := analyticAt_fst.prod (analyticAt_snd.smul analyticAt_const)
    obtain ⟨R,U,hR,_,_,he⟩ := taylor_test (hf.comp_of_eq hA (by simp [A])) m
    exact ((ZerosAt.singleton 0 _).preimage hR rfl).congr (he.mono fun _ h => h.symm)
  apply (ZerosAt.iInter hz).congr
  have ht : Tendsto (fun y : E => (y,(0:F))) (𝓝 x) (𝓝 (x,0)) := continuousAt_id.prodMk continuousAt_const
  filter_upwards [ht.eventually hf.eventually_analyticAt] with y hy
  have ha : AnalyticAt ℂ (fun t => f (y,t)) 0 := hy.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  simp only [mem_iInter,mem_setOf_eq,hT _ ha,Subtype.forall]

omit [FiniteDimensional ℂ E] in
private theorem partial_analytic {f : E × Vec d → Vec n} (hf : AnalyticAt ℂ f (x,0)) :
    AnalyticAt ℂ (fun t : E × Vec d => fderiv ℂ (fun z => f (t.1,z)) t.2) (x,0) := by
  let R := ContinuousLinearMap.inr ℂ E (Vec d)
  have ha : AnalyticAt ℂ (fun t => (fderiv ℂ f t).comp R) (x,0) :=
    ((ContinuousLinearMap.compL ℂ (Vec d) (E × Vec d) (Vec n)).analyticAt_bilinear _).comp (hf.fderiv.prod analyticAt_const)
  apply ha.congr
  filter_upwards [hf.eventually_analyticAt] with t ht
  have he : HasFDerivAt (fun z : Vec d => (t.1,z)) R t.2 :=
    (hasFDerivAt_const t.1 t.2).prodMk (hasFDerivAt_id t.2)
  exact (ht.differentiableAt.hasFDerivAt.comp _ he).fderiv.symm

theorem thick_zerosAt {f : E × Vec d → Vec n} (hf : AnalyticAt ℂ f (x,0)) (k m : ℕ) :
    ZerosAt {y | Thick k m (fun t => f (y,t)) 0} x := by
  let p := fun t : E × Directions d n k => (t.1,t.2.2)
  have hp : AnalyticAt ℂ p (x,0) := analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd)
  let D := fun t : E × Directions d n k => fderiv ℂ (fun z => f (t.1,z)) t.2.2
  have hD : AnalyticAt ℂ D (x,0) := (partial_analytic hf).comp_of_eq hp rfl
  let A := fun t : E × Directions d n k => det ((t.2.1.1.comp (D t)).comp t.2.1.2)
  have hA : AnalyticAt ℂ A (x,0) := (analytic_det _).comp
    (analytic_comp (analytic_comp ((analyticAt_fst.comp analyticAt_fst).comp analyticAt_snd) hD)
      ((analyticAt_snd.comp analyticAt_fst).comp analyticAt_snd))
  have he (y) : minor (k := k) (fun t => f (y,t)) 0 = fun t => A (y,t) := by ext; simp [minor,A,D]
  simpa only [Thick, he] using deep_zerosAt hA (2*k+m)

end ZilberPink.ComplexGerms.LocalBranch
