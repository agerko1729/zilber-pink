import ZilberPink.ExtensionGeometryMarked
import ZilberPink.FlatFlag

/-! An index gap forces local constancy when the filtration is horizontal on every plot. -/

namespace ZilberPink.Coordinates.HorizontalExtension

open Matrix Filter Set ProjectiveModel SplitAnalytic FlatFlag
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : X → Mat r} {x : X}

private theorem no_adjacent_kernel {B S : Vec d → Mat r} (h : HorizontalFrame a B S)
    (ha : ∀ i j, a i ≠ a j + 1) : flagKernel a S = Set.univ := by
  apply eq_univ_of_forall
  intro v j
  have he : step a (S 0) (a j - 1) = step a (S 0) (a j) := by
    unfold step
    congr 1
    ext t
    have hh := ha j t
    change a j - 1 ≤ a t ↔ a j ≤ a t
    omega
  exact he ▸ h.horizontal v j

private theorem flat_projector {B : Vec d → Mat r} {U : Set (Vec d)} (ho : IsOpen U) (hc : IsPreconnected U)
    (h : ∀ t ∈ U, MarkedAt w a Q B t) (ha : ∀ i j, a i ≠ a j + 1)
    {u v : Vec d} (hu : u ∈ U) (hv : v ∈ U) (p : ℤ) :
    projector a (B u) p = projector a (B v) p := by
  ext k l
  let g := fun t => projector a (B t) p k l
  have hd (t : Vec d) (ht : t ∈ U) : HasFDerivAt g (0 : Vec d →L[ℝ] ℂ) t := by
    obtain ⟨_,S,hS⟩ := h t ht
    have he : ∀ᶠ z in 𝓝 (0 : Vec d), t + z ∈ U := by
      apply (continuous_const.add continuous_id : Continuous (fun z : Vec d => t + z)).continuousAt
      simpa using ho.mem_nhds ht
    have h' : HasFDerivAt (fun z => g (t + z)) (0 : Vec d →L[ℝ] ℂ) 0 :=
      hasFDerivAt_projector_zero hS (he.mono fun _ hz => (h _ hz).1) (no_adjacent_kernel hS ha) p k l
    have hs : HasFDerivAt (fun z : Vec d => z - t) (ContinuousLinearMap.id ℝ (Vec d)) t :=
      (hasFDerivAt_id t).sub_const t
    rw [←sub_self t] at h'
    simpa [Function.comp_def] using h'.comp (f:=fun z => z - t) t hs
  exact ho.is_const_of_fderiv_eq_zero hc (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).fderiv) hu hv

theorem near_step_eq_of_no_adjacent (hs : M.Smooth) (h : M.Near x (PlotHodgeAt M w a Q H))
    (ha : ∀ i j, a i ≠ a j + 1) : M.Near x (fun y => ∀ p, step a (H y) p = step a (H x) p) := by
  obtain ⟨P⟩ := hs.2.exists_local_plot x
  have hm := ((P.plot.eventually_of_near (P.center.symm ▸ h)).and P.plot.eventually_plot).mono
    fun _ ht => ht.1.shift ht.2
  obtain ⟨ε,he,hb⟩ := Metric.mem_nhds_iff.mp hm
  apply P.near_of_eventually
  filter_upwards [Metric.ball_mem_nhds 0 he] with t ht
  intro p
  have hp := flat_projector Metric.isOpen_ball (Metric.isConnected_ball he).isPreconnected
    (fun _ hu => hb hu) ha ht (Metric.mem_ball_self he) p
  simp only [Function.comp_apply,P.center] at hp
  have h₁ : (H (P.g t)).det ≠ 0 := (hb ht).1.basis
  ext v
  rw [mem_step_iff_projector _ h₁,mem_step_iff_projector _ h.self.1.basis,hp]

end
end ZilberPink.Coordinates.HorizontalExtension
