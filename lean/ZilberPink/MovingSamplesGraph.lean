import ZilberPink.MovingSamplesSequence
import ZilberPink.MovingSamplesRadius
import ZilberPink.MovingSamplesWindow
import ZilberPink.MovingSamplesCompact

/-!
# Actual tangent samples from a bounded lifting on a sheet

The graph over the sampled member extends to an ambient germ
by coordinate projection. The extension only has to recover
the base coordinates on the member.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation Sampling
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

variable {b : ℕ → X} {h κ g : ℝ} {d m e : ℕ}
    (W : M.SampleWindow L u κ j Z b) (G : ℕ → Vec W.dim → Vec m)

namespace SampleWindow

def graph (a : ℕ) (x : X) : Vec m := G a (M.chart j x ∘ W.π)

theorem analytic_graph {a : ℕ} {x : X} (hj : M.rep x j ≠ 0)
    (hG : AnalyticAt ℂ (G a) (M.chart j x ∘ W.π)) : M.GermAnalytic (W.graph G a) x := by
  let p : Vec n →L[ℂ] Vec W.dim := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (W.π i)
  change AnalyticAt ℂ (G a) (p (M.chart j x)) at hG
  exact ⟨j,hj,G a ∘ p,hG.comp (p.analyticAt _),M.near_of_forall x fun _ => rfl⟩

structure Velocities (g : ℝ) (d : ℕ) (P : Matrix (Fin n) (Fin m) ℂ) where
  y : ℕ → X
  rows : Fin d → Fin n
  v : ℕ → Matrix (Fin m) (Fin d) ℂ
  base : M.BaseSamples L u g j Z y
  sample : Samples L u g (fun a => W.graph G a (y a)) v
  germ : ∀ᶠ a in (L : Filter ℕ), M.chart j (y a) ∘ W.π ∈ W.region a ∧
    W.f a (M.chart j (y a) ∘ W.π) = y a ∧
    dist (M.chart j (y a)) (M.chart j (b a)) ≤ sampleRadius (u a) g ∧
    ∃ B : M.ImmersedPlot (Z a) (y a) d, B.GraphBasis j (W.graph G a) P rows (v a)

variable [IrreducibleSpace X]

theorem exists_samples (hb : M.BaseSamples L u h j Z b) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ h ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ i, Moderate L u h (fun a => M.chart j (b a) i))
    (hk : h < κ) (hg : κ < g) (hc : ((5*(2+m):ℕ):ℝ) ≤ g) (he : ((e+1:ℕ):ℝ) ≤ g)
    (hd : ∀ᶠ a in (L : Filter ℕ), (Order.height (Z a)).toNat = d) {P : Matrix (Fin n) (Fin m) ℂ}
    (hG : ∀ᶠ a in (L : Filter ℕ), ∀ t ∈ W.region a, AnalyticAt ℂ (G a) t ∧ ‖G a t‖ ≤ graphBound (u a) e ∧
      (W.f a t ∈ (Z a : Set X) → P.mulVec (G a t) = M.chart j (W.f a t))) :
    ∃ D : W.Velocities G g d P, ∀ i, Negligible L u h (fun a => M.chart j (b a) i - M.chart j (D.y a) i) := by
  obtain ⟨R,hR,hsize⟩ := exists_sampling_extent hu hk hg
  let K := fun a => M.chartBall j (b a) (R a)
  have hK : ∀ᶠ a in (L : Filter ℕ), IsCompact (K a) ∧ M.point (b a) ∈ K a ∧
      ∀ w ∈ K a, M.rep (M.value w) j ≠ 0 ∧ M.GermAnalytic (W.graph G a) (M.value w) ∧
        (M.value w ∈ (Z a : Set X) → P.mulVec (W.graph G a (M.value w)) = M.chart j (M.value w)) ∧
        ‖W.graph G a (M.value w)‖ ≤ graphBound (u a) e ∧
        (sqLength (M.chart j (M.value w) - M.chart j (b a)) < (sampleRadius (u a) g)^2 → w ∈ interior (K a)) := by
    filter_upwards [hb.compact_balls hM hu hm hR,hb.mem,hsize,W.spec,hG] with a hc hb hr hw hf
    have hpos : 0 < sampleRadius (u a) g := Real.exp_pos _
    refine ⟨hc,⟨hb.2,by simpa using (hpos.trans hr.1).le⟩,fun w h => ?_⟩
    have ht := h.2.trans_lt hr.2
    have hv := hf _ (W.mem_region ht)
    refine ⟨h.1,W.analytic_graph G h.1 hv.1,fun hZ => ?_,hv.2.1,fun hd => ?_⟩
    · rw [hw.2.2 _ hZ h.1 ht] at hv
      exact hv.2.2 hZ
    apply M.interior_chartBall h.1
    rw [dist_eq_norm]
    exact (norm_le_of_sqLength_le hpos.le hd.le).trans_lt hr.1
  obtain ⟨y,s,v,hne,hs,hy⟩ := exists_moving_samples hu (hk.trans hg) hc he hK (hb.mem.mono fun _ h => h.1) hd
  have hmem := hy.mono fun _ h => And.intro h.1 h.2.1.1
  refine ⟨⟨y,s,v,hb.move hu (hk.trans hg).le hm hmem hne,hs,?_⟩,hne⟩
  filter_upwards [hy,hsize,W.spec] with a hy hr hw
  have ht := hy.2.1.2.trans_lt hr.2
  exact ⟨W.mem_region ht,hw.2.2 _ hy.1 hy.2.1.1 ht,by simpa only [dist_eq_norm] using hy.2.2.1,hy.2.2.2⟩

end SampleWindow
end
end ZilberPink.Coordinates.ProjectiveModel
