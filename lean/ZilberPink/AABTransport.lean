import ZilberPink.AABBranches
import ZilberPink.AABLocal
import ZilberPink.AABInterval

/-!
# Punctured fibers over a path

Move every distinct root and the extra distinguished
point simultaneously. Roots need only have local labels.
-/

namespace ZilberPink.PathCover.PolynomialOpen

open Set Filter Function Coordinates unitInterval
open scoped Topology

variable {n : ℕ} {f : Polynomial (Poly n)} {u : I → Vec n}

theorem transport_over_path (hm : f.Monic) (hu : Continuous u) (hg : ∀ t, u t ∈ good f) :
    ∃ E : PlaneMotion, (∀ w, E.map 0 w = w) ∧
      ∀ t, E.follows (fun s => punctured (roots f (u s))) (sectionValue f ∘ u) 0 t := by
  classical
  apply PlaneMotion.exists_global
  intro a
  obtain ⟨g,ha,he⟩ := interior_subset (hg a)
  let J := ↥(roots f (u a))
  let q : I → Option J → ℂ := fun t i => i.elim (sectionValue f (u t)) (fun z => g z (u t))
  have hs : q a none ∉ roots f (u a) := avoids hm (u a)
  have hi (i : J) : q a (some i) = i.val := (ha i).2
  have hinj : Injective (q a) := by
    rintro (_|i) (_|j) h
    · rfl
    · rw [hi] at h
      exact (hs (h.symm ▸ j.property)).elim
    · rw [hi] at h
      exact (hs (h ▸ i.property)).elim
    · rw [hi,hi] at h
      exact congrArg some (Subtype.ext h)
  have hq : ∀ᶠ t in 𝓝 a, ContinuousAt q t := by
    have hc (i : J) : ∀ᶠ t in 𝓝 a, ContinuousAt (g i ∘ u) t :=
      (hu.continuousAt.eventually (ha i).1.eventually_analyticAt).mono fun _ h => h.continuousAt.comp hu.continuousAt
    filter_upwards [eventually_all.mpr hc] with t ht
    refine continuousAt_pi.mpr ?_
    rintro (_|i)
    · exact ((continuous_sectionValue f).comp hu).continuousAt
    · exact ht i
  obtain ⟨E,hE⟩ := PlaneMotion.exists_near hq hinj
  refine ⟨E,?_⟩
  filter_upwards [hE,hu.continuousAt.eventually he] with t ht he'
  refine ⟨fun w => ?_,ht none⟩
  change E.map t w ∉ roots f (u t) ↔ w ∉ roots f (u a)
  apply not_congr
  rw [he',Finset.mem_image]
  constructor
  · rintro ⟨j,_,hj⟩
    have hh := ht (some j)
    rw [hi] at hh
    exact (E.map t).injective (hh.trans hj) ▸ j.property
  · intro hw
    let j : J := ⟨w,hw⟩
    refine ⟨j,Finset.mem_univ _,?_⟩
    exact (ht (some j)).symm.trans (congrArg (E.map t) (hi j))

end ZilberPink.PathCover.PolynomialOpen
