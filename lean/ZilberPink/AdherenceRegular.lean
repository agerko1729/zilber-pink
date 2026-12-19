import ZilberPink.AdherenceAffine
import ZilberPink.AdherenceLift
import ZilberPink.WeierstrassCoordinates

/-!
# A regular patch detects vanishing at a possibly singular point
-/

namespace ZilberPink.ComplexGerms

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

open Weierstrass

/-- The patch is chosen before the test equations. No irreducibility
assumption on the analytic set at the reference point is needed. -/
theorem ZerosAt.exists_attachedChart {d : ℕ} {S U : Set (Vec d)} {x : Vec d}
    (hs : ZerosAt S x) (hx : x ∈ S) (hu : U ∈ 𝓝 x) : Nonempty (AttachedChart S x U) := by
  classical
  induction d with
  | zero => exact AttachedChart.of_interior (Eventually.of_forall fun y => Subsingleton.elim x y ▸ hx) hu
  | succ d ih =>
    by_cases hm : S ∈ 𝓝 x
    · exact AttachedChart.of_interior hm hu
    obtain ⟨F,hF,he⟩ := hs
    have hn : ∃ f ∈ F, ∃ᶠ y in 𝓝 x, f y ≠ 0 := by
      by_contra! hh
      exact hm ((he.and ((eventually_all_finset F).mpr hh)).mono fun _ h => h.1.mpr h.2)
    obtain ⟨f,hf,hn⟩ := hn
    let V := {y ∈ U | ZerosAt S y}
    have hV : V ∈ 𝓝 x := by
      filter_upwards [hu,(eventually_all_finset F).mpr (fun i hi => (hF i hi).eventually_analyticAt),
        he.eventually_nhds] with y hy ha he
      exact ⟨hy,F,ha,he⟩
    obtain ⟨r,hr,ha⟩ := Metric.mem_nhds_iff.mp (hF f hf).eventually_analyticAt
    obtain ⟨y,hy,hy'⟩ := (hn.and_eventually (Metric.ball_mem_nhds x hr)).exists
    obtain ⟨e,he'⟩ := exists_finite_order_coordinates (d := d) (f := f)
      Metric.isOpen_ball (convex_ball _ _).isPreconnected ha ⟨y,hy',hy⟩
    let g := fun t => x + e t
    let b := fun y => e.symm (y - x)
    have hg (t) : AnalyticAt ℂ g t := analyticAt_const.add (e.toContinuousLinearMap.analyticAt _)
    have hb (y) : AnalyticAt ℂ b y :=
      (e.symm.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
    have hg₀ : g (0,0) = x := by change g 0 = x; simp [g]
    have ht : Tendsto g (𝓝 (0,0)) (𝓝 x) := by simpa only [hg₀] using (hg (0,0)).continuousAt.tendsto
    have hv : Vertical (g ⁻¹' S) 0 0 := by
      refine ⟨f ∘ g,(hF f hf).comp_of_eq (hg _) hg₀,?_,(ht.eventually he).mono fun _ h h' => h.mp h' f hf⟩
      simpa only [comp_apply,zero_add,g] using (he' x (Metric.mem_ball_self hr)).ne
    obtain ⟨L⟩ := VerticalChart.lift (U := g ⁻¹' V) (S := g ⁻¹' S)
      (fun t h => h.2.preimage (hg t) rfl) (ht hV) (show g (0,0) ∈ S by rwa [hg₀]) hv (fun _ _ => ih)
    obtain ⟨R⟩ := AttachedChart.push hg hb (by simp [g,b]) (by simp [g,b]) hg₀ L
    exact ⟨R.enlarge fun _ h => h.1⟩
end
end ZilberPink.ComplexGerms
