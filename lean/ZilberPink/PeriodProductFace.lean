import ZilberPink.PeriodProductPlot

/-!
# Surjective projections detect the omitted coordinate faces
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Function Set Filter
open scoped Topology
noncomputable section

open HodgeSum Segre
variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m d e : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {x : X} {y : T}

variable {U : Set X}

def CoordinateTest (M : ProjectiveModel X n) (U : Set X) (x : X) :=
  ∃ (d k : ℕ) (A : M.LocalPlot univ x d) (L : Vec d →L[ℂ] Vec k),
    Surjective L ∧ ∀ᶠ t in 𝓝 0, A.g t ∈ U ↔ ∀ i, L t i ≠ 0

theorem ExactCrossing.test [IrreducibleSpace X] (h : M.ExactCrossing U) (hs : M.Smooth)
    (ho : IsOpen U) (x : X) : M.CoordinateTest U x := by
  by_cases hx : x ∈ U
  · obtain ⟨A⟩ := hs.2.exists_local_plot x
    refine ⟨_,0,A,0,fun y => ⟨0,Subsingleton.elim _ _⟩,?_⟩
    filter_upwards [A.plot.eventually_of_near (M.near_of_isOpen ho (A.center.symm ▸ hx))] with t ht
    exact iff_of_true ht (fun i => Fin.elim0 i)
  obtain ⟨k,d,A,_,hh⟩ := h x hx
  let L : Vec (k+d) →L[ℂ] Vec k := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd d i)
  exact ⟨_,_,A,L,fun x => ⟨Fin.append x 0,left_append _ _⟩,hh⟩

theorem exact_of_tests (h : ∀ x, M.CoordinateTest U x) : M.ExactCrossing U := by
  apply ExactCrossing.of_transverse
  intro x _
  obtain ⟨d,k,A,L,hL,hg⟩ := h x
  exact ⟨d,k,A,L,L.analyticAt _,L.map_zero,by rwa [L.fderiv],hg⟩
end
end ZilberPink.Coordinates.ProjectiveModel
