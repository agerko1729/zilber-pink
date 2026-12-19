import ZilberPink.WallPlotPencils
import ZilberPink.WallPlotParallel
import ZilberPink.JointDiskCounts
import ZilberPink.JointDiskPower
import ZilberPink.ClassCounts

/-!
# Count thresholds on a punctured chart of an actual variation

The count in a parallel marking equals the count in the original lattice.
Only the equations on the cover have to descend through the power map.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set WeightEstimate HodgeMinors ComplexGerms WallPlot
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r d k : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {f : ℂ × Vec d → X}

theorem classCount_transport {x y : X} (γ : Path (M.point x) (M.point y)) (K : ℕ) :
    V.classCount K x = (boundedVectors V.label (V.Q y) (V.transportedFrame γ).val K).ncard :=
  boundedVectors_ncard (e := V.transportChange γ)
    ⟨V.transportChange_integral γ,V.transportChange_isometry γ,fun _ => (columnSpace_mul ..).symm⟩ K

theorem count_pencils (hf : ∀ x, ‖x‖ < 1 → x.1 ≠ 0 → M.AnalyticSource f x) :
    ∃ (m : ℕ) (b : X) (H : Vec d → ℂ → Mat r) (N : Mat r), 0 < m ∧
      Pencils V.weight V.label (V.Q b) H N ∧ Pencils.Joint V.label H ∧
      ∀ᶠ x in 𝓝 (0:ℂ × Vec d), x.1 ≠ 0 → ∀ K,
        V.classCount K (f (x.1^m,x.2)) = (boundedVectors V.label (V.Q b) (Pencils.disk H x) K).ncard := by
  let g := f ∘ down
  have hg : ∀ x ∈ upper d, M.AnalyticSource g x := by
    intro x hx
    exact ProjectiveModel.AnalyticSource.comp (hf _ (down_mem hx).1 (down_mem hx).2) (analytic_down x)
  obtain ⟨H,hH,hD⟩ := V.exists_parallel_source isOpen_upper hg (base d)
  obtain ⟨T,hI,hQ,hT⟩ := hD (deck d) (fun x => congrArg f (down_deck x))
  obtain ⟨m,N,hm,hn,hj⟩ := pencils (fun x hx => (hH x hx).1) hI hQ hT
  refine ⟨m,g (base d),fun y z => H (scale m (z,y)),N,hm,hn,hj,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℂ × Vec d) zero_lt_one] with x hx h₀ K
  obtain ⟨ht,hy⟩ := max_lt_iff.mp (mem_ball_zero_iff.mp hx)
  have hz : 0 < (logCoord x.1).im := upper_of_exp (by rwa [exp_turn_logCoord h₀])
  let u := scale m (logCoord x.1,x.2)
  obtain ⟨γ,he⟩ := (hH u ⟨im_pos hm hz,mem_ball_zero_iff.mpr hy⟩).2
  have hl := V.classCount_transport γ K
  rw [he,show g u = f (x.1^m,x.2) from congrArg f (down_scale m h₀ x.2)] at hl
  exact hl

theorem zerosAt_wall_count (hw : V.weight = 0)
    (hf : ∀ x, ‖x‖ < 1 → x.1 ≠ 0 → M.AnalyticSource f x)
    {g : Vec k → ℂ × Vec d} (hg : AnalyticAt ℂ g 0) (h₀ : g 0 = 0) (K l : ℕ) :
    ZerosAt {z | (g z).1 = 0 ∨ l ≤ V.classCount K (f (g z))} 0 := by
  obtain ⟨m,b,H,N,hm,h,hj,he⟩ := V.count_pencils hf
  rw [hw] at h
  obtain ⟨A,hA,ha⟩ := h.count_equations hj K l
  have hb : ZerosAt {x : ℂ × Vec d | x.1 = 0} 0 := .zero analyticAt_fst
  apply (hb.union hA).descend_power (T := {x | x.1 = 0 ∨ l ≤ V.classCount K (f x)}) hm _ hg h₀
  filter_upwards [ha,he] with x ha he
  change x.1 = 0 ∨ x ∈ A ↔ x.1^m = 0 ∨ l ≤ V.classCount K (f (x.1^m,x.2))
  by_cases hx : x.1 = 0
  · simp [hx,hm.ne']
  rw [ha hx,he hx]
  simp only [hx,pow_ne_zero _ hx]

end ZilberPink.Coordinates.Variation
