import ZilberPink.PeriodExcessChart
import ZilberPink.PeriodFactorCofinite

/-!
# A countable family of proper hyperplane sections meeting every positive-dimensional subvariety
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

namespace ProjectiveModel
open TopologicalSpace Module
variable (M : ProjectiveModel X n)

def testPlane (j i : Fin n) (u : ℕ) := {x | M.rep x i = denseSeq ℂ u * M.rep x j}

theorem isClosed_testPlane (j i : Fin n) (u : ℕ) : IsClosed (M.testPlane j i u) := by
  let p : Vec n →ₗ[ℂ] ℂ := LinearMap.proj i - denseSeq ℂ u • LinearMap.proj j
  have he : M.testPlane j i u = {x | p (M.rep x) = 0} :=
    Set.ext fun _ => sub_eq_zero.symm
  rw [he]
  exact M.isClosed_rep_ker p

theorem meets_testPlane [IrreducibleSpace X] (Y : Subvariety X) (hd : 0 < sdim Y) :
    ∃ j i u, M.testPlane j i u ≠ univ ∧ ((Y : Set X) ∩ M.testPlane j i u).Nonempty := by
  obtain ⟨D,_,hn,hA⟩ := M.generic_immersedPlot Y
  obtain ⟨x,hx,hD⟩ := not_subset.mp hn
  obtain ⟨A⟩ := hA x hx hD
  let d := (Order.height Y).toNat
  have hd' : 0 < d := by change (0:ℤ) < d at hd;omega
  let F := M.chart A.j ∘ A.g
  let L := fderiv ℂ F 0
  have ha : AnalyticAt ℂ F 0 := A.plot.analytic_chart A.chart.self_of_nhds
  have hi : L (1 : Vec d) ≠ 0 := by
    intro h
    have h' := A.immersed (h.trans (map_zero L).symm)
    exact one_ne_zero (congrFun h' ⟨0,hd'⟩ : (1:ℂ) = 0)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hi
  let p : Vec n →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hL : Surjective (p.comp L) := by
    intro z
    refine ⟨(z / p (L 1)) • (1 : Vec d),?_⟩
    rw [map_smul]
    exact div_mul_cancel₀ _ hi
  have hf := (p.hasStrictFDerivAt.comp 0 ha.hasStrictFDerivAt).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr hL)
  let S := {u | ∃ t, A.g t ∈ (Y : Set X) ∧ M.rep (A.g t) A.j ≠ 0 ∧ F t i = u}
  have hs : S ∈ 𝓝 (F 0 i) := by
    change S ∈ 𝓝 (p (F 0))
    rw [← hf]
    exact (A.lands.and A.chart).mono fun t ht => ⟨t,ht.1,ht.2,rfl⟩
  obtain ⟨u,hu⟩ := (denseRange_denseSeq ℂ).exists_mem_open isOpen_interior
    ⟨_,mem_interior_iff_mem_nhds.mpr hs⟩
  obtain ⟨t,ht,hj,he⟩ := interior_subset hu
  refine ⟨A.j,i,u,?_,A.g t,ht,(div_eq_iff hj).mp he⟩
  intro h
  have hh : p ∘ F =ᶠ[𝓝 0] fun _ => denseSeq ℂ u :=
    A.chart.mono fun v hv => (div_eq_iff hv).mpr (show A.g v ∈ M.testPlane A.j i u from h.symm ▸ mem_univ _)
  have hz := hh.fderiv_eq (𝕜 := ℂ)
  have hh' : p.comp L = 0 :=
    (p.hasStrictFDerivAt.comp 0 ha.hasStrictFDerivAt).hasFDerivAt.fderiv.symm.trans
      (hz.trans (fderiv_const_apply ..))
  exact hi (congrArg (fun f : Vec d →L[ℂ] ℂ => f 1) hh')

end ProjectiveModel
end
end ZilberPink.Coordinates
