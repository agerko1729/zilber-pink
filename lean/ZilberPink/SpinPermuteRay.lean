import ZilberPink.SpinDimensionCriterion
import ZilberPink.PermutedSpinLive
import ZilberPink.GermAnalytic

/-! Holomorphic sections of the highest lines in a pointwise ternary splitting. -/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Coordinates Matrix Set Function Filter
open scoped Topology
noncomputable section

variable {A : ModelObj} {r : ℕ} {W : Variation A.M r} {x : A.X}

private theorem analytic_step {v : Vec r} {p : ℤ} (hv : v ∈ step W.label (W.H x x) p) :
    ∃ u : A.X → Vec r, A.M.GermAnalytic u x ∧ u x = v ∧
      A.M.Near x (fun y => u y ∈ step W.label (W.H x y) p) := by
  obtain ⟨B⟩ := A.smooth.2.exists_local_plot x
  have hx := W.openPatch x x (W.covers x)
  obtain ⟨F,hF⟩ := W.transversality x _ B.g B.plot (B.plot.eventually_of_near (B.center.symm ▸ hx))
  have hh := hF.flags.self_of_nhds.2 p
  rw [Function.comp_apply,B.center] at hh
  obtain ⟨c,hc,he⟩ := hh.symm ▸ hv
  let g := fun t => (F t).mulVec c
  let a := B.q ∘ A.M.chart B.j
  have h₀ : a x = 0 := B.origin
  have hg : AnalyticAt ℂ g (a x) := by
    rw [h₀]
    apply analyticAt_pi_iff.mpr
    intro j
    change AnalyticAt ℂ (fun t => ∑ k, F t j k * c k) 0
    apply Finset.analyticAt_fun_sum
    exact fun k _ => (hF.analytic j k).mul analyticAt_const
  have ha : A.M.GermAnalytic a x := B.germAnalytic_parameters
  refine ⟨g ∘ a,ha.comp hg,by rw [Function.comp_apply,h₀]; exact he,?_⟩
  have ht : Tendsto (a ∘ A.M.value) (𝓝 (A.M.point x)) (𝓝 0) := by
    simpa only [Function.comp_apply,ProjectiveModel.value_point,h₀] using ha.continuousAt.tendsto
  have h := (A.M.eventually_point_iff x _).mp (ht.eventually hF.flags)
  refine (B.recovers.and h).mono fun y hy => ?_
  have hh' : step W.label (F (a y)) p = step W.label (W.H x (B.g (a y))) p := hy.2.2 p
  have he' : B.g (a y) = y := (hy.1 (mem_univ y)).2
  rw [he'] at hh'
  rw [←hh']
  exact ⟨c,hc,rfl⟩

theorem highest_germ {ι : Type} [Fintype ι] {F : A.X → ι → Frame} {P : ι → MTQuotient r 3}
    (h : A.M.Near x (fun y => Splits (F y) P W.label (W.H x y))) (i : ι) :
    ∃ v : A.X → Vec 3, A.M.GermAnalytic v x ∧
      A.M.Near x (fun y => v y ≠ 0 ∧ v y ∈ piece (F y i).label (F y i).H 1) := by
  obtain ⟨v,hv,hn⟩ := Joint.exists_high (F x i).polarized (F x i).shape
  have hu := (h.self.lift i).maps_step (F x i).polarized.basis (W.polarized x x (W.covers x)).basis 1
    (piece_le_step le_rfl hv)
  obtain ⟨g,hg,h₀,he⟩ := analytic_step (A:=A) (W:=W) hu
  let q := (P i).q.mulVecLin.toContinuousLinearMap
  have ha : A.M.GermAnalytic (q ∘ g) x := hg.comp (q.analyticAt _)
  have hd : (q ∘ g) x = v := by
    change (P i).q.mulVec (g x) = v
    rw [h₀,mulVec_mulVec,(P i).right_inv,one_mulVec]
  have hn' : A.M.Near x (fun y => (q ∘ g) y ≠ 0) := by
    apply (A.M.eventually_point_iff x (fun t => (q ∘ g) (A.M.value t) ≠ 0)).mp
    exact ha.continuousAt.eventually_ne (show (q ∘ g) x ≠ 0 from hd.symm ▸ hn)
  refine ⟨q ∘ g,ha,(hn'.and (he.and (h.and (W.openPatch x x (W.covers x))))).mono fun y hy => ⟨hy.1,?_⟩⟩
  have hh := (hy.2.2.1.proj i).maps_step (W.polarized x y hy.2.2.2).basis (F y i).polarized.basis 1 hy.2.1
  obtain ⟨w,hw,hnw⟩ := Joint.exists_high (F y i).polarized (F y i).shape
  obtain ⟨t,ht⟩ := Permuted.highest_multiple (F y i).polarized (F y i).shape hnw hw hh
  change (P i).q.mulVec (g y) ∈ _
  rw [ht]
  exact FiniteMonodromy.columns_smul hw t

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
