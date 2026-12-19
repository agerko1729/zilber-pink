import ZilberPink.YUOrbit
import ZilberPink.YULogarithm
import ZilberPink.YUMatrices
import ZilberPink.YRCoefficients

/-!
# Flags on logarithm charts

Local lifts of the punctured torus differ by locally
constant integral translations. A graph of logarithms
provides an analytic example of the paired test. Its
quotient and reference vertices are constant filtered
vector spaces. It models the parameter test alone.
-/

namespace ZilberPink.PairedFlags

open Coordinates Set Filter
open scoped Topology

namespace Logarithm

variable {d : ℕ}

theorem project_sub {v w : Vec d} (h : project v = project w) : project (v - w) = project 0 := by
  apply (project_eq_iff _ _).mpr
  rw [sub_zero]
  exact (project_eq_iff _ _).mp h

theorem overlap {X : Type*} [TopologicalSpace X] {x : X} {v w : X → Vec d}
    (hv : ContinuousAt v x) (hw : ContinuousAt w x)
    (he : ∀ᶠ t in 𝓝 x, project (v t) = project (w t)) :
    ∃ a ∈ integerGrid d, ∀ᶠ t in 𝓝 x, v t = a + w t := by
  let a := v x - w x
  refine ⟨a,(project_eq_iff _ _).mp he.self_of_nhds,?_⟩
  have hp : project a = project 0 := project_sub he.self_of_nhds
  filter_upwards [he,(hv.sub hw).eventually (branch_project_near a)] with t ht hh
  change branch a (project (v t - w t)) = v t - w t at hh
  rw [project_sub ht,← hp,branch_center] at hh
  rw [hh,sub_add_cancel]

end Logarithm

namespace Graph

variable {d : ℕ}

theorem integral_overlap {X : Type*} [TopologicalSpace X] {x : X} {v w : X → Vec d}
    (hv : ContinuousAt v x) (hw : ContinuousAt w x)
    (he : ∀ᶠ t in 𝓝 x, Logarithm.project (v t) = Logarithm.project (w t)) :
    ∃ A : Mat (d+1), FixedSpan.Integral A ∧ FixedSpan.Integral A⁻¹ ∧ A.det ≠ 0 ∧
      ∀ᶠ t in 𝓝 x, matrix d (v t) = A * matrix d (w t) := by
  obtain ⟨a,ha,hh⟩ := Logarithm.overlap hv hw he
  have hb : -a ∈ integerGrid d := by
    intro i _
    obtain ⟨n,hn⟩ := ha i (mem_univ i)
    exact ⟨-n,by change ((-n : ℤ) : ℂ) = -a i; rw [Int.cast_neg,← hn]⟩
  have hm : matrix d a * matrix d (-a) = 1 := by
    change (family d).period a * (family d).period (-a) = 1
    rw [← ShearFamily.period_add]
    exact (congrArg (family d).period (add_neg_cancel a)).trans (family d).period_zero
  refine ⟨matrix d a,matrix_integral d ha,?_,(family d).period_det _,?_⟩
  · rw [Matrix.inv_eq_right_inv hm]
    exact matrix_integral d hb
  exact hh.mono fun t ht => by rw [ht]; exact (family d).period_add _ _

noncomputable def block {s : ℕ} (U : Submodule ℂ (Vec s)) (b : Vec s) : SuspensionBlock s U b :=
  (diagram s).orbitBlock (family (s+s)) (grade (s+s)) 1 (by simp) 0 (missing (s+s))
    (fun v _ => diagram_lifts s v b)

end Graph
end ZilberPink.PairedFlags

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set PairedFlags

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {z : X} {hs : M.Smooth}
    {B : V.SquareSpan z hs} (F : B.Coefficients)

noncomputable def Coefficients.graphTest : F.Suspension :=
  fun i => Graph.block (F.P i).range (F.P i B.seed)

end ZilberPink.Coordinates.Variation.SquareSpan
