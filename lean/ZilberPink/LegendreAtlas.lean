import ZilberPink.LegendreCompare
import ZilberPink.UpperChartsDefs
import ZilberPink.ComplexTopology

/-!
# The integral elliptic period atlas pulled back by a holomorphic parameter
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

structure Parameter (M : ProjectiveModel X n) where
  f : X → ℂ
  nonzero : ∀ x, f x ≠ 0
  ne_one : ∀ x, f x ≠ 1
  continuous : Continuous (f ∘ M.value)
  analytic : ∀ d (g : Vec d → X), M.Plot g → AnalyticAt ℂ (f ∘ g) 0

namespace Parameter

variable (A : Parameter M)

def sheet := Patch.pick ∘ A.f

theorem near {x : X} {P : ℂ → Prop} (h : ∀ᶠ t in 𝓝 (A.f x), P t) : M.Near x (P ∘ A.f) :=
  (M.eventually_point_iff x _).mp ((A.continuous.tendsto (M.point x)).eventually h)

def charts : UpperCharts M where
  patch i := A.f ⁻¹' (A.sheet i).region
  covers x := Patch.covers (A.nonzero x) (A.ne_one x)
  openPatch i _ hi := A.near ((A.sheet i).isOpen.mem_nhds hi)
  change i j x := Patch.transition (A.sheet i) (A.sheet j) (A.f x)
  id_change i x _ := by rw [Patch.transition_self,Matrix.SpecialLinearGroup.coe_one]
  cocycle i j k x _ _ _ := by rw [← Matrix.SpecialLinearGroup.coe_mul,Patch.transition_comp]
  locallyConstant i j x hi hj := (A.near (Patch.near_transition hi hj)).mono
    (fun _ he => congrArg (fun g : Patch.G => (g : Patch.ZMat)) he)
  det _ _ _ _ _ := Matrix.SpecialLinearGroup.det_coe _
  value i := (A.sheet i).value ∘ A.f
  pos i _ hi := (A.sheet i).positive_value hi
  analytic i d g hg hi := ((A.sheet i).analytic_value hi).comp_of_eq (A.analytic d g hg) rfl
  mobius _ _ _ hi hj := Patch.mobius hi hj

end Parameter
end
end ZilberPink.Legendre
