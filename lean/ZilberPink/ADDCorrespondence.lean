import ZilberPink.ADDPlane
import ZilberPink.ACUEnds

/-!
# Two scalar images of a plane correspondence

At any nearby solution except the center, if the joint
parameter has isolated fibers and both value germs vary,
the projections of the analytic correspondence fill both
parameter neighborhoods.
-/

namespace ZilberPink.ComplexGerms

open Filter Set PeriodEnds
open scoped Topology

variable {Y : Type} {q q' : ℂ → Y}
    {a b : ℂ × ℂ → ℂ} {S : Set (ℂ × ℂ)} {x : ℂ × ℂ}

private theorem both_vary (hs : ZerosAt S x) (hx : x ∈ S) (ha : AnalyticAt ℂ a x)
    (hv : Varies q (a x)) (he : ∀ᶠ u in 𝓝[S] x, q (a u) = q' (b u))
    (hn : ∃ᶠ u in 𝓝[S] x, a u ≠ a x) : ∃ᶠ u in 𝓝[S] x, b u ≠ b x := by
  have hm := hs.map_nhdsWithin_of_nonconstant ha hn
  have h₀ : q (a x) = q' (b x) := (eventually_nhdsWithin_iff.mp he).self_of_nhds hx
  intro no
  apply hv
  rw [← hm,eventually_map]
  filter_upwards [he,no] with u hu hn he'
  exact he' (hu.trans ((congrArg q' (not_ne_iff.mp hn)).trans h₀.symm))

theorem ZerosAt.germ_eq_of_correspondence (hs : ZerosAt S x) (hx : x ∈ S)
    (ha : AnalyticAt ℂ a x) (hb : AnalyticAt ℂ b x)
    (hi : ∀ᶠ u in 𝓝 x, a u = a x → b u = b x → u = x)
    (hv : Varies q (a x)) (hv' : Varies q' (b x))
    (he : ∀ᶠ u in 𝓝[S] x, q (a u) = q' (b u)) (hn : ∃ᶠ u in 𝓝 x, u ∈ S ∧ u ≠ x) :
    map q (𝓝 (a x)) = map q' (𝓝 (b x)) := by
  have h₁ : ∃ᶠ u in 𝓝[S] x, a u ≠ a x := by
    intro no
    have h₂ : ∃ᶠ u in 𝓝[S] x, b u ≠ b x := by
      intro no'
      apply hn
      filter_upwards [hi,eventually_nhdsWithin_iff.mp no,eventually_nhdsWithin_iff.mp no'] with u hi hu hu' h
      exact h.2 (hi (not_ne_iff.mp (hu h.1)) (not_ne_iff.mp (hu' h.1)))
    exact both_vary hs hx hb hv' (he.mono fun _ h => h.symm) h₂ no
  have h₂ := both_vary hs hx ha hv he h₁
  rw [← hs.map_nhdsWithin_of_nonconstant ha h₁,← hs.map_nhdsWithin_of_nonconstant hb h₂,map_map,map_map]
  exact map_congr he

theorem ZerosAt.eventually_germ_eq_of_correspondence (hs : ZerosAt S x)
    (ha : AnalyticAt ℂ a x) (hb : AnalyticAt ℂ b x) :
    ∀ᶠ y in 𝓝 x, y ∈ S → y ≠ x →
      (∀ᶠ u in 𝓝 y, a u = a y → b u = b y → u = y) →
      Varies q (a y) → Varies q' (b y) →
      (∀ᶠ u in 𝓝[S] y, q (a u) = q' (b u)) → map q (𝓝 (a y)) = map q' (𝓝 (b y)) := by
  have hh : ∀ᶠ y in 𝓝 x, ZerosAt S y := by
    obtain ⟨F,hF,he⟩ := hs
    filter_upwards [(eventually_all_finset F).mpr (fun i hi => (hF i hi).eventually_analyticAt),
      he.eventually_nhds] with y hF he
    exact ⟨F,hF,he⟩
  filter_upwards [hs.nonisolated_plane,ha.eventually_analyticAt,hb.eventually_analyticAt,hh] with y hn ha hb hs hy ne hi h₁ h₂ he
  exact hs.germ_eq_of_correspondence hy ha hb hi h₁ h₂ he (hn hy ne)

end ZilberPink.ComplexGerms
