import ZilberPink.AAQBase
import ZilberPink.AARClose
import ZilberPink.ZOUnique
import ZilberPink.ZOLifts
import ZilberPink.Curve

/-!
# Residue comparison when the low locus is a singleton
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set Precision
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {j : Fin n} {y b : ℕ → X}

theorem BaseLocus.eq_points_of_ne_whole (B : BaseLocus (M := M) I u j (M.pointsOf b) b)
    (hd : sdim (whole X) ≤ 1) (hne : ∀ᶠ a in (I : Filter ℕ), B.Y a ≠ whole X) :
    B.Y =ᶠ[(I : Filter ℕ)] M.pointsOf b := by
  letI := M.t1
  filter_upwards [B.contains,hne] with a hle hne
  obtain ⟨t,he⟩ := eq_point_of_lt_curve (M.height_lt_top (whole X)) hd hne
  have hb : b a = t := by
    rw [he] at hle
    exact hle (Set.mem_singleton _)
  exact he.trans (congrArg ZilberPink.point hb.symm)

theorem BaseLocus.residue_of_singleton (B : BaseLocus (M := M) I u j (M.pointsOf b) b)
    (h : B.Y =ᶠ[(I : Filter ℕ)] M.pointsOf b) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hb : M.BaseSamples I u g j (M.pointsOf b) b) (hy : M.BaseSamples I u g j (M.pointsOf y) y)
    (hm : ∀ i, Moderate I u g (fun a => M.chart j (b a) i))
    (hc : ∀ i, Negligible I u g (fun a => M.chart j (b a) i - M.chart j (y a) i)) :
    y =ᶠ[(I : Filter ℕ)] b := by
  obtain ⟨C⟩ := hy.exists_locus hu.2
  filter_upwards [h,B.eq_of_residue C hb hy hu hM hm hc,C.contains] with a h he hle
  rw [← he,h] at hle
  exact hle (Set.mem_singleton _)

omit [IrreducibleSpace X] in
theorem baseSamples_of_bounded_points {c : ℕ}
    (hs : ∀ᶠ k : ℕ in atTop, ∀ Y ∈ M.chartBounded k, ∃ x, M.SeparatedTests Y k ((k : ℝ)^c) x)
    (hu : Tendsto u (I : Filter ℕ) atTop) (hj : ∀ᶠ a in (I : Filter ℕ), M.rep (y a) j ≠ 0)
    (hb : ∀ᶠ a in (I : Filter ℕ), M.pointsOf y a ∈ M.chartBounded (u a)) :
    M.BaseSamples I u c j (M.pointsOf y) y := by
  refine baseSamples_of_separated hu ?_ hj
  filter_upwards [hu.eventually hs,hb] with a hs hb
  obtain ⟨t,ht⟩ := hs _ hb
  have he : t = y a := ht.1
  exact he ▸ ht

end ZilberPink.Coordinates.ProjectiveModel
