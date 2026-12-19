import ZilberPink.CorrespondenceRankOrbit
import ZilberPink.LegendrePeriod
import ZilberPink.CorrespondenceRankRational
import ZilberPink.CorrespondenceRankParameter

/-!
# Rationality and joint orbit dimension of an elliptic correspondence
-/

namespace ZilberPink.Legendre

open Coordinates Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {x : X} {T : Mat 2}

theorem MatchGerm.orbits {A B : UpperCharts M} {e : RationalChange 2}
    (h : MatchGerm A B e.l x x) (hs : M.Smooth) :
    (A.variation.directSum B.variation rfl).pointOrbitRank = A.variation.pointOrbitRank := by
  letI := M.pathConnected_points
  funext y
  let γ := PathConnectedSpace.somePath (M.point x) (M.point y)
  let E := (B.variation.transportChange γ * e) * (A.variation.transportChange γ)⁻¹
  have he : M.Near y (fun z => Matches E.l (A.value y z) (B.value y z)) := h.along hs γ
  exact he.self.orbit_eq

variable {A B : Parameter M} (hs : M.Smooth)
include hs

theorem domain_le_of_match (hn : ¬ M.Near x (fun y => A.charts.value x y = A.charts.value x x))
    (hT : T.det ≠ 0) (he : M.Near x (fun y => Matches T (A.charts.value x y) (B.charts.value x y))) :
    (A.variation.directSum B.variation rfl).data.a (whole X) ≤ 1 := by
  obtain ⟨e,c,hc,rfl⟩ := rational_match hs hn hT he
  have hg : MatchGerm A.charts B.charts e.l x x := he.mono fun _ h => h.unscaled hc
  let U := A.variation.directSum B.variation rfl
  have hh := U.domain_isGreatest (whole X)
  rw [hg.orbits hs] at hh
  rw [hh.unique (A.variation.domain_isGreatest (whole X))]
  exact A.variation.domain_le_one_low_rank (by decide) _

variable {y : ℂ → ℂ} (hn : ¬ M.Near x (fun u => A.f u = A.f x))
    (hb : M.Near x (fun u => B.f u = y (A.f u - A.f x))) (he : Corresponds (A.f x) y)
include hn hb he

theorem rational_of_corresponds :
    ∃ e : RationalChange 2, ∀ᶠ t in 𝓝 0,
      Matches e.l ((Patch.pick (A.f x)).value (A.f x+t)) ((Patch.pick (y 0)).value (y t)) := by
  obtain ⟨T,hT,ht⟩ := he
  obtain ⟨e,c,hc,rfl⟩ := rational_match hs (Parameter.marked_nonconstant hn) hT (matchGerm_of_graph hb ht)
  exact ⟨e,ht.mono fun _ h => h.unscaled hc⟩

theorem domain_le_of_corresponds : (A.variation.directSum B.variation rfl).data.a (whole X) ≤ 1 := by
  obtain ⟨T,hT,ht⟩ := he
  exact domain_le_of_match hs (Parameter.marked_nonconstant hn) hT (matchGerm_of_graph hb ht)

end
end ZilberPink.Legendre
