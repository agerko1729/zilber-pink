import ZilberPink.BKUBalanceFiber

/-!
# Period dimension forced by optimality for a larger system

These restrictions on individual optima need neither arithmetic
special subvarieties nor finiteness of optima.
-/

namespace ZilberPink.Coordinates.Variation.LocalHodgeRepresentation

open Set
noncomputable section
variable {B : ModelObj} {r s : ℕ} {V : Variation B.M r} {U : Variation B.M s}
    (h : V.LocalHodgeRepresentation U) {Y Z : Subvariety B.X} {A : Set B.X}
    (hz : Z ∈ optima V.data.e (inside A)) (hy : Y ∈ inside A)

include h hz hy in
/-- A strict enlargement with the same represented orbit
dimension would consume more relative rank than its dimension
increase. -/
theorem optimum_orbit_growth (hr : V.relativeOrbitRank (B := B) U Y - V.relativeOrbitRank (B := B) U Z ≤ 1) :
    CodimensionTest.OrbitGrowth (A := B) U Z Y := by
  intro W hw hzw
  have hi := hz.2 W (Subset.trans hw hy) hzw
  have hd := sdim_strictMono B.smooth.1 hzw
  have he := h.relativeOrbitRank_mono (B := B) hw
  unfold relativeOrbitRank at he hr
  simp only [source_defect_sdim] at hi
  omega

include h hz hy in
theorem optimum_period_bound (hle : Z ≤ Y) :
    sdim Y - U.data.p Y ≤ sdim Z - U.data.p Z +
      max 0 (V.relativeOrbitRank (B := B) U Y - V.relativeOrbitRank (B := B) U Z - 1) := by
  obtain ⟨T, ht, hl, he, hp⟩ := U.exists_same_orbit_extension (B := B) hle
  rcases ht.eq_or_lt with ht | ht
  · rw [← ht] at hp
    omega
  have hi := hz.2 T (Subset.trans hl hy) ht
  have ha := h.relativeOrbitRank_mono (B := B) hl
  have hm := U.period_mono ht.le
  simp only [source_defect_sdim] at hi
  unfold relativeOrbitRank at ha ⊢
  omega

include h in
/-- If the represented period dimension is smaller than the
input dimension, every optimal singleton must lose strictly
more relative orbit dimension than this period gap. -/
theorem optimum_point_period_gap {x : B.X} (hx : ZilberPink.point x ∈ optima V.data.e (inside (Y : Set B.X)))
    (hp : U.data.p Y < sdim Y) :
    sdim Y - U.data.p Y < V.relativeOrbitRank (B := B) U Y - V.relativeOrbitRank (B := B) U (ZilberPink.point x) := by
  have he := h.optimum_period_bound (B := B) hx (show Y ∈ inside (Y : Set B.X) from Subset.rfl) hx.1
  rw [B.point_dim x, U.period_point x] at he
  omega

include h in
theorem optimum_point_full_period {x : B.X} (hx : ZilberPink.point x ∈ optima V.data.e (inside (Y : Set B.X)))
    (hr : V.relativeOrbitRank (B := B) U Y ≤ max 1 (sdim Y - U.data.p Y)) :
    U.data.p Y = sdim Y := by
  refine (U.period_le_sdim Y).antisymm (le_of_not_gt fun hp => ?_)
  have he := h.optimum_point_period_gap (B := B) hx hp
  have hn := h.relativeOrbitRank_nonneg (B := B) (ZilberPink.point x)
  omega

end
end ZilberPink.Coordinates.Variation.LocalHodgeRepresentation
