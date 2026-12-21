import ZilberPink.BKUBranchSurface
import ZilberPink.BKUBranchLocus
import ZilberPink.BKUFiberBranchFactors

/-!
# Two slice tests and the remaining atypical points on a product of punctured lines
-/

namespace ZilberPink.Coordinates.BKU

open Function Set Filter
open scoped Topology
noncomputable section

open AffineLine DualLie
variable {P Q : Finset ℂ} {r n : ℕ} (V : Variation (model P) r) (W : Variation (model Q) n)
    (hw : W.weight = V.weight)
variable {z : Plane P Q} {Γ : Subgroup (RationalChange (n+r))}
    (hg : (V.productSum W hw).monodromyGroup z ≤ Γ)
    (hl : (V.productSum W hw).DomainLevel (smooth_plane P Q) z Γ)

theorem special_curve_of_loss {Y : Subvariety (Plane P Q)}
    (hY : sdim Y = 1) (h : (V.productSum W hw).data.a Y < (V.productSum W hw).data.a (whole _)) :
    Y ∈ (V.productSum W hw).data.special := by
  intro Z hlt he
  have ht := sdim_strictMono (show Order.height (whole (Plane P Q)) < ⊤ from (smooth_plane P Q).1)
  have hz : Z = whole (Plane P Q) := (le_whole Z).eq_or_lt.resolve_right (fun hk => by
    have h₁ := ht hlt
    have h₂ : sdim Z < sdim (whole (Plane P Q)) := ht hk
    rw [dim_plane] at h₂
    omega)
  subst Z
  exact h.ne ((V.productSum W hw).domain_eq_smooth (smooth_plane P Q) hlt.le he.symm)

include hl in
theorem finite_curves_iff_slices_analytic :
    (curvesIn ((V.productSum W hw).atypicalByDimension hg)).Finite ↔ (V.productSum W hw).FiniteSlices := by
  rw [←V.product_curves_finite_iff W hw]
  constructor
  · intro hf
    refine hf.subset ?_
    rintro Y ⟨hd,ha⟩
    refine ⟨?_,hd⟩
    rw [(V.productSum W hw).atypicalByDimension_eq (smooth_plane P Q) hg hl,Variation.chosenCombined,
      Variation.chosenImageNumerical_eq,Variation.imageNumerical_eq_smooth _ (smooth_plane P Q)]
    exact Or.inl ⟨special_curve_of_loss V W hw hd (by omega),(V.branch_curve_defect_iff W hw hd).mpr ha⟩
  intro hf
  let B : ModelObj := ⟨Plane P Q,_,(model P).segre (model Q),smooth_plane P Q⟩
  let R := {Y : Subvariety (Plane P Q) | sdim Y = 1}
  have h : (R ∩ (V.productSum W hw).atypicalByDimension hg).Finite := by
    refine finite_divisors_of_period_drop B (V.productSum W hw) hg hl R ?_ ?_
    · intro Y hY
      change sdim (whole (Plane P Q)) ≤ sdim Y + 1
      rw [dim_plane,show sdim Y = 1 from hY]
      norm_num
    exact hf.subset fun Y hY => ⟨hY.1,V.branch_loss_ge_two W hw hY.2⟩
  exact h.subset fun _ hY => ⟨hY.2,hY.1⟩

include hl in
theorem finite_curves_iff_slices (hp : IsProperMap ((V.productSum W hw).hodgePeriodMap hg (smooth_plane P Q))) :
    (curvesIn (atypical (V.productSum W hw) hg)).Finite ↔ (V.productSum W hw).FiniteSlices := by
  rw [atypical_eq (V.productSum W hw) hg (smooth_plane P Q) hl hp,
    Variation.atypicalBySheaf_eq _ (smooth_plane P Q) hg hl]
  exact finite_curves_iff_slices_analytic V W hw hg hl

include hl in
/-- The factor tests omit the opposite constant summands when
ambient monodromy accounts for all orbit directions in both systems. -/
theorem finite_curves_iff_factors (hp : IsProperMap ((V.productSum W hw).hodgePeriodMap hg (smooth_plane P Q)))
    (hV : V.OrbitFromMonodromy) (hW : W.OrbitFromMonodromy) :
    (curvesIn (atypical (V.productSum W hw) hg)).Finite ↔ V.exceptionalPoints.Finite ∧ W.exceptionalPoints.Finite := by
  rw [finite_curves_iff_slices V W hw hg hl hp,←V.product_curves_finite_iff W hw]
  exact V.product_curves_finite_iff_factors W hw hV hW

local instance : T1Space ((model P).Product (model Q)) := ((model P).segre (model Q)).t1

include hl in
/-- Neither point test is asserted to hold for arbitrary
variations. The points tested on the surface include the
singular-image clause and exclude all atypical curves. -/
theorem product_iff_points (hp : IsProperMap ((V.productSum W hw).hodgePeriodMap hg (smooth_plane P Q))) :
    (maximalMembers (atypical (V.productSum W hw) hg)).Finite ↔ (V.productSum W hw).FiniteSlices ∧
      ∃ H : ℕ, ∀ x ∈ outsideCurves (atypical (V.productSum W hw) hg),
        (V.productSum W hw).intrinsicHeight (point x) ≤ H := by
  let B : ModelObj := ⟨Plane P Q,_,(model P).segre (model Q),smooth_plane P Q⟩
  have hs : atypical (V.productSum W hw) hg ⊆ (V.productSum W hw).data.special := by
    rw [←Variation.pathSpecial_eq_smooth _ (smooth_plane P Q)]
    exact fun _ h => h.1
  have hn : whole (Plane P Q) ∉ atypical (V.productSum W hw) hg := by
    rw [atypical_eq (V.productSum W hw) hg (smooth_plane P Q) hl hp,
      Variation.atypicalBySheaf_eq _ (smooth_plane P Q) hg hl,
      Variation.atypicalByDimension_eq _ (smooth_plane P Q) hg hl,Variation.chosenCombined,
      Variation.chosenImageNumerical_eq,Variation.imageNumerical_eq_smooth _ (smooth_plane P Q)]
    rintro (h | ⟨_,h⟩)
    · exact lt_irrefl _ h.2
    exact ((V.productSum W hw).domainGeometry (smooth_plane P Q) hg hl).2.2 (eq_univ_of_subset (image_subset_iff.mp h) rfl)
  exact (surface_criterion B (V.productSum W hw) (dim_plane P Q) hn hs).trans
    (and_congr_left fun _ => finite_curves_iff_slices V W hw hg hl hp)

end
end ZilberPink.Coordinates.BKU
