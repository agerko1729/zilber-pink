import ZilberPink.CorrespondenceRankGerm
import ZilberPink.LegendreLocalRank

/-!
# Pulling an elliptic period match back from a parameter graph
-/

namespace ZilberPink.Legendre

open Coordinates Function Filter Set
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {x : X} {A B : Parameter M} {T : Mat 2} {y : ℂ → ℂ}

theorem Parameter.marked_nonconstant (hn : ¬ M.Near x (fun u => A.f u = A.f x)) :
    ¬ M.Near x (fun u => A.charts.value x u = A.charts.value x x) := by
  let q := A.f x
  let i := Patch.pick q
  have hi : q ∈ i.region := Patch.covers (A.nonzero x) (A.ne_one x)
  have h : ∀ᶠ z in 𝓝 q, i.value z = i.value q → z = q := by
    have hc : AnalyticAt ℂ (fun _ : ℂ => i.value q) q := analyticAt_const
    rcases (i.analytic_value hi).eventually_eq_or_eventually_ne hc with he | he
    · have h' : i.value =ᶠ[𝓝 q] fun _ => i.value q := he
      have ht := h'.deriv_eq
      rw [deriv_const] at ht
      exact ((i.deriv_value_ne hi) ht).elim
    filter_upwards [eventually_nhdsWithin_iff.mp he] with z hz hq
    by_contra hh
    exact hz hh hq
  intro hm
  exact hn (((A.near h).and hm).mono fun _ hl => hl.1 hl.2)

theorem matchGerm_of_graph (hb : M.Near x (fun u => B.f u = y (A.f u - A.f x)))
    (he : ∀ᶠ t in 𝓝 0, Matches T ((Patch.pick (A.f x)).value (A.f x+t)) ((Patch.pick (y 0)).value (y t))) :
    MatchGerm A.charts B.charts T x x := by
  have hh : B.f x = y 0 := by simpa only [sub_self] using hb.self
  have h : Tendsto (fun t : ℂ => t-A.f x) (𝓝 (A.f x)) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const : Continuous (fun t : ℂ => t-A.f x)).tendsto (A.f x)
  apply ((A.near (h.eventually he)).and hb).mono
  rintro u ⟨hu,hv⟩
  change Matches T ((Patch.pick (A.f x)).value (A.f u)) ((Patch.pick (B.f x)).value (B.f u))
  rw [hh,hv]
  simpa only [comp_apply,add_sub_cancel] using hu

end
end ZilberPink.Legendre
