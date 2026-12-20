import ZilberPink.PlaneBundleOuter

/-!
# Finitely many coordinate patches with smooth cutoffs
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open scoped Matrix.Norms.Elementwise

namespace PlaneBundle

open RiemannCover CauchySystem Metric
open scoped ContDiff
variable {r : ℕ} {A : Atlas r}

/-- At every point some cutoff is identically one on a neighborhood.
Outside a bounded set only the chart at infinity is used. -/
structure Cutoffs (A : Atlas r) where
  ι : Type
  finite : Fintype ι
  idx : ι → A.ι
  g : ι → ℂ → ℂ
  smooth : ∀ i, Field plane (g i)
  supported : ∀ i, tsupport (g i) ⊆ A.U (idx i)
  one : ∀ z, ∃ i, g i =ᶠ[𝓝 z] fun _ => 1
  last : ι
  last_eq : idx last = A.last
  R : ℝ
  outer : ∀ z, R < ‖z‖ → g last z = 1 ∧ ∀ i ≠ last, g i z = 0

attribute [instance] Cutoffs.finite

theorem Atlas.exists_cutoffs (A : Atlas r) : Nonempty (Cutoffs A) := by
  classical
  obtain ⟨g,R,hg,hs,hr⟩ := A.exterior_cut
  choose i hi using A.covers
  choose B hB using fun z => Spot.exists_small (A := plane) ((A.opened (i z)).mem_nhds (hi z))
  let V z := {t : ℂ | (B z).bump =ᶠ[𝓝 t] fun _ => 1}
  have hv (z) : V z ∈ 𝓝 z := eventually_eventually_nhds.mpr (B z).selector.one
  obtain ⟨S,_,hS⟩ := (isCompact_closedBall (0:ℂ) R).elim_nhds_subcover V (fun z _ => hv z)
  let K := ⋃ z : S, (B z.val).set
  obtain ⟨a,ha⟩ := (isCompact_iUnion (fun z : S => (B z.val).compact)).exists_bound_of_continuousOn
    continuous_id.continuousOn

  let f : Option S → ℂ → ℂ := fun j => j.elim g fun z => (B z.val).bump
  refine ⟨⟨Option S,inferInstance,(fun j => j.elim A.last (fun z => i z.val)),f,?_,?_,?_,none,rfl,max R a,?_⟩⟩
  · rintro (_|j)
    · exact hg
    exact (B j.val).selector.test.1
  · rintro (_|j)
    · exact hs
    exact (B j.val).supported.trans (hB j.val)
  · intro z
    by_cases hz : R < ‖z‖
    · exact ⟨none,((continuous_norm.tendsto z).eventually (lt_mem_nhds hz)).mono fun t ht => hr t ht⟩
    have hh : z ∈ closedBall (0:ℂ) R := by simpa using le_of_not_gt hz
    obtain ⟨u,hu,hv⟩ := mem_iUnion₂.mp (hS hh)
    exact ⟨some ⟨u,hu⟩,hv⟩
  intro z hz
  have hh : z ∉ K := fun h => ((le_max_right R a).trans_lt hz).not_ge (ha z h)
  refine ⟨hr z ((le_max_left _ _).trans_lt hz),?_⟩
  rintro (_|j) he
  · exact (he rfl).elim
  exact image_eq_zero_of_notMem_tsupport (fun ht => hh (mem_iUnion.mpr ⟨j,(B j.val).supported ht⟩))

end PlaneBundle
end
end ZilberPink.Coordinates
