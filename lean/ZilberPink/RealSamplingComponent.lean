import ZilberPink.RealSamplingCost

/-!
# Preservation of real prime germs within a connected component
-/

namespace ZilberPink.Precision.RealSampling

open Filter Coordinates MvPolynomial PrimeChart Separation Locus
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} {S : ℕ → Set (Vec n)}
open Set Metric

private theorem convex_real (n : ℕ) : Convex ℝ {w : Vec n | star w = w} := by
  intro x hx y hy a b _ _ _
  change star x = x at hx
  change star y = y at hy
  change star (a • x + b • y) = a • x + b • y
  simp [hx,hy]

private theorem real_component (N : MaximalSystem L u x) (a : ℕ) (hz : ∀ i ∈ N.s, eval (x a) (N.p a i) = 0)
    (hx : star (x a) = x a) (hc : ∀ w ∈ PrimeChart.locus (N.prime a), ∀ i ∈ N.s, eval (star w) (N.p a i) = 0)
    {T : Set (Vec n)} (h : ∀ᶠ w in 𝓝 (x a), w ∈ PrimeChart.locus (N.prime a) → star w = w → w ∈ T) :
    ∀ᶠ w in 𝓝 (x a), w ∈ PrimeChart.locus (N.prime a) → star w = w → w ∈ connectedComponentIn T (x a) := by
  obtain ⟨j,R,⟨F⟩⟩ := N.exists_local_sheet a hz
  let b := x a ∘ j
  have hf := F.analytic b (mem_ball_self F.pos)
  have ht : Tendsto F.lift (𝓝 b) (𝓝 (x a)) := by simpa only [b,F.center] using hf.continuousAt.tendsto
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (inter_mem (ball_mem_nhds b F.pos) (ht.eventually h))
  let U := ball b r ∩ {w : Vec (dimension N.s) | star w = w}
  have hb : b ∈ U := ⟨mem_ball_self hr,congrArg (fun w : Vec n => w ∘ j) hx⟩
  have hU : MapsTo F.lift U T := fun w hw =>
    (hh hw.1).2 (F.mem_locus (hh hw.1).1) (F.real_lift hx hc (hh hw.1).1 hw.2)
  have hpre : IsPreconnected (F.lift '' U) := ((convex_ball b r).inter (convex_real _)).isPreconnected.image _
    (F.analytic.continuousOn.mono fun _ hw => (hh hw.1).1)
  have he := hpre.subset_connectedComponentIn (show x a ∈ F.lift '' U from ⟨b,hb,F.center⟩) hU.image_subset
  have hp : 0 < 32*((1+dimension N.s)*R) := by have := F.pos; positivity
  filter_upwards [ball_mem_nhds (x a) hp,(selectMap j).continuous.continuousAt (ball_mem_nhds b hr)] with w hw ht hl hr
  exact he ⟨w ∘ j,⟨ht,congrArg (fun v : Vec n => v ∘ j) hr⟩,F.recovers w hw (fun i hi => hl _ ((N.chart a).row_mem hz hi))⟩

theorem Stable.component (h : Stable L u S) (hu : Tendsto u (L : Filter ℕ) atTop)
    (hr : ∀ᶠ a in (L : Filter ℕ), ∀ w ∈ S a, star w = w) (x : ℕ → Vec n) :
    Stable L u (fun a => connectedComponentIn (S a) (x a)) := by
  intro y hy N
  have hm : ∀ᶠ a in (L : Filter ℕ), y a ∈ S a := hy.mono fun _ h => connectedComponentIn_subset _ _ h
  have hh : ∀ᶠ a in (L : Filter ℕ), star (y a) = y a := (hm.and hr).mono fun _ h => h.2 _ h.1
  filter_upwards [hy,hh,h y hm N,N.system.zero,N.conjugate_rows hu hh] with a hy hh h hz hc
  rw [connectedComponentIn_eq hy]
  exact real_component N a hz hh hc h

theorem closed_component_inter {α : Type} [TopologicalSpace α] {A T : Set α} {z : α}
    (hz : z ∈ A) (h : IsClosed (A ∩ T)) : IsClosed (connectedComponentIn A z ∩ T) := by
  let C := connectedComponentIn A z
  have hc : C ⊆ A := connectedComponentIn_subset _ _
  have ht : C ⊆ A ∩ closure C := subset_inter hc subset_closure
  have he : A ∩ closure C ⊆ C := (isPreconnected_connectedComponentIn.subset_closure ht inter_subset_right).subset_connectedComponentIn
    (ht (mem_connectedComponentIn hz)) inter_subset_left
  have hh : C ∩ T = (A ∩ T) ∩ closure C := subset_antisymm
    (fun _ h => ⟨⟨hc h.1,h.2⟩,subset_closure h.1⟩) (fun _ h => ⟨he ⟨h.1.1,h.2⟩,h.1.2⟩)
  change IsClosed (C ∩ T)
  rw [hh]
  exact h.inter isClosed_closure

end
end ZilberPink.Precision.RealSampling
