import ZilberPink.CountableOptima
import ZilberPink.CurveCriterion
import ZilberPink.SaturatedConclusion
import ZilberPink.SmoothOrbit

/-!
# The numerical locus at period dimension one

On a smooth base of any dimension, every proper special
subvariety has period dimension zero when the ambient period
dimension is one. The numerical locus then consists of all
points with orbit dimension at least two below the maximum.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) {Z : Subvariety X}
    (hs : M.Smooth) (hp : V.data.p (whole X) = 1)

include hs hp

theorem period_zero_of_numerical_period_one (hZ : Z ∈ V.data.numerical) :
    V.data.p Z = 0 := by
  have hne : Z ≠ whole X := by rintro rfl; exact lt_irrefl _ hZ.2
  have hl := V.period_lt_of_special_smooth hs hZ.1 hne
  have hn : 0 ≤ V.data.p Z := Int.natCast_nonneg _
  omega

/-- Each numerical member is maximal in this case. -/
theorem maximal_numerical_period_one :
    maximalMembers V.data.numerical = V.data.numerical := by
  refine Subset.antisymm (fun _ h => h.1) (fun _ h => ⟨h, fun Y hY hlt => ?_⟩)
  exact h.1 Y hlt (V.group_eq_of_period_zero_smooth hs
    (V.period_zero_of_numerical_period_one hs hp hY) hlt.le).symm

theorem locus_numerical_period_one :
    locus V.data.numerical = {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole X)} := by
  letI := M.t1
  ext x
  constructor
  · intro h
    obtain ⟨Z, hZ, hx⟩ := mem_iUnion₂.mp h
    have hz := V.period_zero_of_numerical_period_one hs hp hZ
    have ha := V.orbit_of_max_group_smooth hs hx (V.dimPointLie_eq_of_period_zero_smooth hs hz hx)
    have hd : V.data.a Z - V.data.p Z < V.data.a (whole X) - V.data.p (whole X) := hZ.2
    change V.pointOrbitRank x + 2 ≤ V.data.a (whole X)
    omega
  · intro h
    change V.pointOrbitRank x + 2 ≤ V.data.a (whole X) at h
    obtain ⟨Y, hY, hle, hg⟩ := V.exists_special_above hs.1 (point x)
    have ha := V.domain_eq_smooth hs hle hg.symm
    rw [V.domain_point] at ha
    have hn : 0 ≤ V.data.p Y := Int.natCast_nonneg _
    refine mem_iUnion₂.mpr ⟨Y, ⟨hY, ?_⟩, hle (mem_singleton x)⟩
    change V.data.a Y - V.data.p Y < V.data.a (whole X) - V.data.p (whole X)
    omega

end ZilberPink.Coordinates.Variation
