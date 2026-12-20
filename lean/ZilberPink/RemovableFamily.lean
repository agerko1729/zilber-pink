import ZilberPink.LowFamilyImages
import ZilberPink.ThinRemovable
import ZilberPink.AnalyticCritical

/-!
# Removability across countable unions of lower-dimensional analytic images

The pieces may use arbitrary source subsets. Enlarging them to
open sets of analyticity gives a thin image containing the union.
Continuity identifies the original function with its local extension.
-/

namespace ZilberPink.Coordinates.LowerDimension

open Set Module Filter
open scoped Topology

variable {k : ℕ} {S U : Set (Vec k)} {x : Vec k}

theorem Small.exists_thinImage (h : Small k S) : ∃ T, ThinImage T ∧ S ⊆ T := by
  induction h with
  | @image d W f hd hf =>
    let A := {y | AnalyticAt ℂ f y}
    have ha : IsOpen A := isOpen_iff_mem_nhds.mpr fun _ hy => hy.eventually_analyticAt
    refine ⟨f '' A,thinImage_of_rank_lt ha (fun _ hy => hy) ?_,image_mono hf⟩
    intro y _
    exact lt_of_le_of_lt (LinearMap.finrank_range_le _) (by simpa using hd)
  | subset _ he ih =>
    obtain ⟨T,hT,hs⟩ := ih
    exact ⟨T,hT,he.trans hs⟩
  | union _ ih =>
    choose T hT hs using ih
    exact ⟨⋃ i, T i,ThinImage.iUnion hT,iUnion_mono hs⟩

theorem Small.analyticAt_scalar (h : Small k S) {f : Vec k → ℂ}
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt f y) (ha : ∀ᶠ y in 𝓝 x, y ∉ S → AnalyticAt ℂ f y) : AnalyticAt ℂ f x := by
  obtain ⟨T,hT,he⟩ := h.exists_thinImage
  have hb := hc.self_of_nhds.norm.eventually_lt_const (lt_add_one ‖f x‖)
  obtain ⟨g,hg,hgf⟩ := hT.removable (ha.mono fun _ hy hn => hy (fun hh => hn (he hh))) (hb.mono fun _ hy _ => hy.le)
  exact hg.congr ((hgf.and hc).mono fun _ hy => hy.1 hy.2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f : Vec k → E}

theorem Small.analyticAt_removable (h : Small k S) (hc : ∀ᶠ y in 𝓝 x, ContinuousAt f y)
    (ha : ∀ᶠ y in 𝓝 x, y ∉ S → AnalyticAt ℂ f y) : AnalyticAt ℂ f x := by
  let L := (finBasis ℂ E).equivFun.toContinuousLinearEquiv
  have he : AnalyticAt ℂ (L ∘ f) x := by
    apply analyticAt_pi_iff.mpr
    intro i
    refine h.analyticAt_scalar (hc.mono fun _ hy => (continuous_apply i).continuousAt.comp (L.continuous.continuousAt.comp hy)) ?_
    exact ha.mono fun _ hy hn => analyticAt_pi_iff.mp ((L.analyticAt _).comp (hy hn)) i
  exact ((L.symm.analyticAt _).comp he).congr (Eventually.of_forall fun _ => L.symm_apply_apply _)

theorem Small.analyticOnNhd_removable (h : Small k S) (ho : IsOpen U) (hc : ContinuousOn f U)
    (ha : AnalyticOnNhd ℂ f (U \ S)) : AnalyticOnNhd ℂ f U := by
  intro x hx
  exact h.analyticAt_removable ((ho.eventually_mem hx).mono fun _ hy => (hc _ hy).continuousAt (ho.mem_nhds hy))
    ((ho.eventually_mem hx).mono fun _ hy hn => ha _ ⟨hy,hn⟩)

end ZilberPink.Coordinates.LowerDimension
