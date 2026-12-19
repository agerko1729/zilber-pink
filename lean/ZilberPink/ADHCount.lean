import ZilberPink.ADAStable
import ZilberPink.ClassCounts
import ZilberPink.ACPClosed

/-!
# Counts of bounded integral classes on punctured disks

The list of classes in a transported marking stabilizes after
a power substitution. The cardinality is independent of the
marking, so it stabilizes on the original punctured disk.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Energy.Hermitian Energy.Hermitian.EndCover HodgeMinors
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hw : V.weight = 0) (K : ℕ)

include hw

theorem eventually_classCount_disk {p : ℂ} {R : ℝ} {f : ℂ → X} (hR : 0 < R)
    (hf : ∀ t ∈ finiteEnd p R, M.HolomorphicCurveAt f t) :
    ∃ n, ∀ᶠ t in 𝓝[≠] p, V.classCount K (f t) = n := by
  let x := f (around p (R/2) 0)
  obtain ⟨D, _, H, h⟩ := V.holomorphicDisk_gradedLift hf (half_pos hR) (half_lt_self hR)
    (Path.refl (M.point x))
  obtain ⟨S, _, hS⟩ := h.stable_classes (p := 0) (by simpa using hw) K
  obtain ⟨u, hu, hu'⟩ := exists_disk_parameter (p := p) (half_pos hR) D.pos
  refine ⟨S.card, ?_⟩
  filter_upwards [hu.eventually D.marked, hu.eventually hS] with t ht hs
  rw [hu'] at ht
  obtain ⟨_, γ, he, _⟩ := ht
  have heq : boundedVectors V.label (V.Q x) (D.frame (u t) (logCoord (u t))) K =
      (S : Set (Vec r)) := Set.ext fun v => (hs v).symm
  exact (boundedVectors_ncard he K).trans ((congrArg Set.ncard heq).trans (Set.ncard_coe_finset S))

theorem diskTest_classCount (l : ℕ) : M.DiskTest {x | l ≤ V.classCount K x} := by
  intro f hf hh
  obtain ⟨n, hn⟩ := V.eventually_classCount_disk hw K zero_lt_one hf
  obtain ⟨t, ht, he⟩ := (hh.and_eventually hn).exists
  exact hn.mono fun _ h => le_trans ht (he.trans h.symm).le

theorem isClosed_classCount_of_principal {d l : ℕ} (hs : M.SmoothOfDim d)
    (h : M.PlotPrincipal {x | l ≤ V.classCount K x}) : IsClosed {x | l ≤ V.classCount K x} := by
  apply h.isClosed _ (V.diskTest_classCount hw K l)
  apply isOpen_compl_iff.mp
  exact (M.isOpen_points_iff _).mpr fun x hx => ProjectiveModel.PlotAnalyticSet.near_compl h.analytic hs hx

end ZilberPink.Coordinates.Variation
