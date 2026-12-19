import ZilberPink.CorrespondencePoint
import ZilberPink.CorrespondencePointBaire
import ZilberPink.CorrespondenceRank

/-!
# The rational period relation for a joint domain of dimension one
-/

namespace ZilberPink.Legendre

open Set Coordinates Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {A B : UpperCharts M} {x i j : X} {f : Vec d → X}

theorem rational_match_on_plot (hf : M.Plot f) (hi : f 0 ∈ A.patch i) (hj : f 0 ∈ B.patch j)
    (ha : ¬ ∀ᶠ t in 𝓝 0, A.value i (f t) = A.value i (f 0))
    (hb : ¬ ∀ᶠ t in 𝓝 0, B.value j (f t) = B.value j (f 0))
    (hl : ∀ᶠ t in 𝓝 0, (A.variation.directSum B.variation rfl).pointOrbitRank (f t) ≤ 1) :
    ∃ e : RationalChange 2, ∀ᶠ t in 𝓝 0, Matches e.l (A.value i (f t)) (B.value j (f t)) := by
  apply exists_match_germ (A.analytic i d f hf hi) (B.analytic j d f hf hj) ha hb
  filter_upwards [hf.eventually_of_near (A.openPatch _ _ hi),hf.eventually_of_near (B.openPatch _ _ hj),hl]
    with t h₁ h₂ h
  exact (pointRank_le_one_iff h₁ h₂).mp h

theorem domain_le_one_iff_match (hs : M.Smooth)
    (ha : ¬ M.Near x (fun t => A.value x t = A.value x x))
    (hb : ¬ M.Near x (fun t => B.value x t = B.value x x)) :
    (A.variation.directSum B.variation rfl).data.a (whole X) ≤ 1 ↔
      ∃ e : RationalChange 2, MatchGerm A B e.l x x := by
  let W := A.variation.directSum B.variation rfl
  constructor
  · intro h
    obtain ⟨L⟩ := hs.2.exists_local_plot x
    have hn (U : UpperCharts M) (hu : ¬ M.Near x (fun t => U.value x t = U.value x x)) :
        ¬ ∀ᶠ t in 𝓝 0, U.value x (L.g t) = U.value x (L.g 0) := by
      rw [L.center]
      exact fun he => hu (L.near_of_eventually he)
    obtain ⟨e,he⟩ := rational_match_on_plot L.plot (by rw [L.center]; exact A.covers x)
      (by rw [L.center]; exact B.covers x) (hn A ha) (hn B hb)
      (Eventually.of_forall fun t => ((W.domain_isGreatest (whole X)).2 ⟨L.g t,mem_univ _,rfl⟩).trans h)
    exact ⟨e,L.near_of_eventually he⟩
  rintro ⟨e,h⟩
  have he := W.domain_isGreatest (whole X)
  rw [h.orbits hs] at he
  rw [he.unique (A.variation.domain_isGreatest (whole X))]
  exact A.variation.domain_le_one_low_rank (by decide) _

theorem Parameter.domain_le_one_iff_match {U V : Parameter M} (hs : M.Smooth)
    (hu : ¬ M.Near x (fun t => U.f t = U.f x)) (hv : ¬ M.Near x (fun t => V.f t = V.f x)) :
    (U.variation.directSum V.variation rfl).data.a (whole X) ≤ 1 ↔
      ∃ e : RationalChange 2, MatchGerm U.charts V.charts e.l x x :=
  Legendre.domain_le_one_iff_match hs (Parameter.marked_nonconstant hu) (Parameter.marked_nonconstant hv)

end
end ZilberPink.Legendre
