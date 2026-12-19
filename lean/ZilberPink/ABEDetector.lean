import ZilberPink.AAYRepresentative
import ZilberPink.DetectorAnalytic

/-!
# Point group containment tests on a common affine neighborhood
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Tensor
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

structure DetectorDomain (U : Set (Vec n)) : Prop where
  isOpen : IsOpen U
  analytic : ∀ w ∈ U, ∀ i j, AnalyticAt ℂ (fun v => D.S (L.q v) i j) w
  invertible : ∀ w ∈ U, (D.S (L.q w)).det ≠ 0
  flags : ∀ y, M.rep y L.j ≠ 0 → M.chart L.j y ∈ U → y ∈ V.patch D.i ∧
    ∀ p, step V.label (D.S (L.q (M.chart L.j y))) p = step V.label (V.H D.i y) p

theorem exists_detectorDomain :
    ∃ U ∈ 𝓝 (M.chart L.j x), D.DetectorDomain U := by
  have hj : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  obtain ⟨W,hW,he⟩ := L.recovers.in_chart hj
  have ht : Tendsto L.q (𝓝 (M.chart L.j x)) (𝓝 0) := L.origin ▸ L.analytic.continuousAt.tendsto
  have ha : ∀ᶠ w in 𝓝 (M.chart L.j x), ∀ i j, AnalyticAt ℂ (fun v => D.S (L.q v) i j) w :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      ((D.frame.analytic i j).comp_of_eq L.analytic L.origin).eventually_analyticAt
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp (ha.and ((ht.eventually D.frame.flags).and ((ht.eventually D.eventually_shift).and hW)))
  refine ⟨U,ho.mem_nhds hx,ho,fun _ h => (hU h).1,fun _ h => (hU h).2.1.1,?_⟩
  intro y hy h
  obtain ⟨_,⟨_,hf⟩,hs,hw⟩ := hU h
  have hr := (he y hy hw (Set.mem_univ y)).2
  exact ⟨hr ▸ hs.mem,fun p => by simpa only [Function.comp_apply,hr] using hf p⟩

theorem DetectorDomain.transfer {D : V.ArithmeticPatch L} {U : Set (Vec n)} (H : D.DetectorDomain U)
    {Y : Subvariety X} {y t : X} {k : ℕ} (P : M.LocalPlot (Y : Set X) y k)
    (hy : M.rep y L.j ≠ 0) (ht : M.rep t L.j ≠ 0) (hy' : M.chart L.j y ∈ U) (ht' : M.chart L.j t ∈ U)
    (he : ∀ f : Vec n → ℂ, AnalyticOnNhd ℂ f U →
      M.Near y (fun z => z ∈ (Y : Set X) → f (M.chart L.j z) = 0) →
      M.Near t (fun z => z ∈ (Y : Set X) → f (M.chart L.j z) = 0)) :
    V.germGroup Y D.i t ⊆ V.germGroup Y D.i y := by
  classical
  obtain ⟨z,_,hz,hz',hh⟩ := V.germGroup_attained P (H.flags y hy hy').1
  rw [hz']
  apply V.germGroup_subset
  obtain ⟨b⟩ := exists_lineDetector (V.markedGroup_rational hz)
  let f := fun s w => (rho b.m b.k (D.S (L.q w))⁻¹).mulVec b.v s
  have hf (s) : AnalyticOnNhd ℂ (f s) U := fun w hw =>
    rho_inv_mulVec_analyticAt b.m b.k (H.analytic w hw) (H.invertible w hw) b.v s
  have hiff (u) (hj : M.rep u L.j ≠ 0) (hw : M.chart L.j u ∈ U) :
      V.markedGroup D.i u ⊆ V.markedGroup D.i z ↔ ∀ s, Tensor.weight V.weight V.label s < 0 → f s (M.chart L.j u) = 0 :=
    (V.markedGroup_subset_iff_balanced (V.markedGroup_rational hz) b hz Set.Subset.rfl (H.flags u hj hw).1).trans
      (weight_zero_iff_filtered (V.polarized D.i u (H.flags u hj hw).1) b.integral.real (H.invertible _ hw) (H.flags u hj hw).2)
  have hnear (u) (hj : M.rep u L.j ≠ 0) (hw : M.chart L.j u ∈ U) :
      M.Near u (fun v => M.rep v L.j ≠ 0 ∧ M.chart L.j v ∈ U) :=
    ⟨L.j,hj,U,H.isOpen.mem_nhds hw,fun _ hj hw => ⟨hj,hw⟩⟩
  let ι := {s : Word r b.m b.k // Tensor.weight V.weight V.label s < 0}
  let A := fun (s : ι) u => u ∈ (Y : Set X) → f s.val (M.chart L.j u) = 0
  have hA (s : ι) : ∀ᶠ v in 𝓝 (M.point t), A s (M.value v) := by
    apply (M.eventually_point_iff t _).mpr
    apply he (f s.val) (hf s.val)
    exact ((hnear y hy hy').and hh).mono fun v hv hY =>
      (hiff v hv.1.1 hv.1.2).mp (hv.2 hY).2 _ s.property
  have hB := (M.eventually_point_iff t _).mp (eventually_all.mpr hA)
  exact ((hnear t ht ht').and hB).mono fun v hv hY =>
    ⟨(H.flags v hv.1.1 hv.1.2).1,(hiff v hv.1.1 hv.1.2).mpr (fun s hs => hv.2 ⟨s,hs⟩ hY)⟩

end ZilberPink.Coordinates.Variation.ArithmeticPatch
