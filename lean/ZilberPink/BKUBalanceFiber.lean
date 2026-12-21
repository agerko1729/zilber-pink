import ZilberPink.BKUBalanceSupport
import ZilberPink.CodimensionTestFiber

/-!
# A sharper dimension bound using the period of the represented system

Inside the envelope, enlarge the smaller input as far as possible
without increasing its represented orbit dimension. The relative
period-fiber inequality gives a dimension lower bound on this
enlargement. No algebraic model of the period map is required.
-/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section
variable {B : ModelObj} {r s : ℕ} {V : Variation B.M r} {U : Variation B.M s}
    (h : V.LocalHodgeRepresentation U) (hb : B.M.StableOverAlgebraics)
    (hu : U.ArithmeticSpecials (B := B)) {Z Y T : Subvariety B.X} {x : B.X}

/-- An enlargement with the same orbit dimension and at least
the generic fiber dimension on the larger input. -/
theorem exists_same_orbit_extension (U : Variation B.M s) (hle : Z ≤ Y) :
    ∃ T, Z ≤ T ∧ T ≤ Y ∧ U.data.a T = U.data.a Z ∧
      sdim Y - U.data.p Y ≤ sdim T - U.data.p T := by
  let G := {T : Subvariety B.X | T ≤ Y ∧ U.data.a T = U.data.a Z}
  have hm := sdim_strictMono B.smooth.1
  obtain ⟨T, ht, hl⟩ := exists_maximal_above sdim G (sdim Y)
    (fun _ he => hm.monotone he.1) (fun _ _ _ _ he => hm he) (show Z ∈ G from ⟨hle, rfl⟩)
  refine ⟨T, hl, ht.1.1, ht.1.2, CodimensionTest.relative_fiber (A := B) U ht.1.1 ?_⟩
  intro W hw hlt
  exact lt_of_le_of_ne (U.domain_mono hlt.le) fun he => ht.2 W ⟨hw, he.symm.trans ht.1.2⟩ hlt

/-- A lower bound on the dimension of an arithmetic extension
of Z in the envelope of Y having the same represented rank. -/
def orbitExtensionBound (U : Variation B.M s) (Z Y : Subvariety B.X) : ℤ :=
  max (sdim (hb.envelope Z)) (sdim (hb.envelope Y) - U.data.p (hb.envelope Y) + U.data.p (hb.envelope Z))

include hu in
theorem ArithmeticSpecials.exists_arithmetic_orbit_extension (hle : Z ≤ Y) :
    ∃ T, hb.envelope Z ≤ T ∧ T ≤ hb.envelope Y ∧ Chow.DefinedOverAlgebraics B.M.chow (T : Set B.X) ∧
      U.data.a T = U.data.a Z ∧ U.orbitExtensionBound hb Z Y ≤ sdim T := by
  have he := hb.envelope_le (hb.envelope_defined Y) (hle.trans (hb.le_envelope Y))
  obtain ⟨T, ht, hy, ha, hf⟩ := U.exists_same_orbit_extension (B := B) he
  refine ⟨hb.envelope T, ht.trans (hb.le_envelope T), hb.envelope_le (hb.envelope_defined Y) hy,
    hb.envelope_defined T, (hu.domain_envelope hb T).trans (ha.trans (hu.domain_envelope hb Z)), ?_⟩
  have hp := U.period_mono ht
  have hm := (sdim_strictMono B.smooth.1).monotone
  exact (max_le (hm ht) (by omega)).trans (hm (hb.le_envelope T))

namespace LocalHodgeRepresentation

include h hu in
/-- The residual point must lose more relative orbit dimension
than this dimension bound, even after accounting for the
actual size of the excess. -/
theorem residual_extension_bound (hx : x ∈ V.residualDrops hb Y) :
    U.orbitExtensionBound hb (ZilberPink.point x) Y + (V.data.a Y - V.pointOrbitRank x - sdim (hb.envelope Y)) ≤
      V.relativeOrbitRank (B := B) U Y - V.relativeOrbitRank (B := B) U (ZilberPink.point x) := by
  obtain ⟨T, hl, hr, _, he, hd⟩ := hu.exists_arithmetic_orbit_extension hb
    (show ZilberPink.point x ≤ Y from singleton_subset_iff.mpr hx.1)
  have hi := hx.2.2 T hl hr
  have hm := h.increment B.smooth hr
  rw [he, hu.domain_envelope hb Y] at hm
  simp only [source_defect_sdim] at hi
  unfold relativeOrbitRank
  rw [V.domain_point]
  omega

include h hu in
theorem residual_empty_of_period_gap
    (hd : V.relativeOrbitRank (B := B) U Y ≤ max 1 (sdim (hb.envelope Y) - U.data.p (hb.envelope Y))) :
    V.residualDrops hb Y = ∅ := by
  rcases le_max_iff.mp hd with hd | hd
  · exact h.residual_empty_of_relative_one hb hu hd
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hp := h.relativeOrbitRank_nonneg (B := B) (ZilberPink.point x)
  have he := h.residual_extension_bound hb hu hx
  have hz := hx.2.1
  have hn : 0 ≤ U.data.p (hb.envelope (ZilberPink.point x)) := Int.natCast_nonneg _
  unfold orbitExtensionBound at he
  omega

include h hu in
theorem optimum_extension_bound
    (hy : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X))
    (hz : Z ∈ optima V.data.e (inside (Y : Set B.X)))
    (hn : ¬ Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X)) :
    U.orbitExtensionBound hb Z Y - sdim Z <
      V.relativeOrbitRank (B := B) U Y - V.relativeOrbitRank (B := B) U Z := by
  obtain ⟨T, hl, hr, _, he, hd⟩ := hu.exists_arithmetic_orbit_extension hb (show Z ≤ Y from hz.1)
  rw [(hb.envelope_eq_iff Y).mpr hy] at hr
  have ht : Z < hb.envelope Z := lt_of_le_of_ne (hb.le_envelope Z) fun eq => hn ((hb.envelope_eq_iff _).mp eq.symm)
  have hi := hz.2 T hr (ht.trans_le hl)
  have hm := h.increment B.smooth hr
  rw [he] at hm
  simp only [source_defect_sdim] at hi
  unfold relativeOrbitRank
  omega

end LocalHodgeRepresentation
end
end ZilberPink.Coordinates.Variation
