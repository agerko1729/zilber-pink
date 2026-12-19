import ZilberPink.CFConclusion
import ZilberPink.CurveCriterion
import ZilberPink.FFAxes
import ZilberPink.SaturatedConclusion

/-!
# Small orbit spread in the presence of a constant quotient

A quotient of period rank zero supplies a uniform lower
bound for every point orbit dimension. A direct sum supplies
an upper bound by the sum of the two orbit dimensions.
These estimates require no independence of the summands.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (C : Variation M s)

theorem directSum_domain_le (hw : V.weight = C.weight) (Z : Subvariety X) :
    (V.directSum C hw).data.a Z ≤ V.data.a Z + C.data.a Z := by
  obtain ⟨x, hx, he⟩ := ((V.directSum C hw).domain_isGreatest Z).1
  have hv := (V.domain_isGreatest Z).2 ⟨x, hx, rfl⟩
  have hc := (C.domain_isGreatest Z).2 ⟨x, hx, rfl⟩
  have hh := (V.directSum_point_increment C hw x).le.trans
    (Filtered.rank_mono (parabolicSpace C.label (C.H x x)) (V.rightAxis_le C hw x))
  change _ ≤ C.pointOrbitRank x at hh
  omega

variable {V C} {k : ℤ}

/-- The quotient need only have period rank zero. Its own
orbit dimension can be arbitrarily large. -/
theorem spread_of_constant_quotient (h : V.LocalHodgeQuotient C) (hs : M.Smooth)
    (hp : C.data.p (whole X) = 0) (hd : V.data.a (whole X) - C.data.a (whole X) ≤ k) :
    V.OrbitSpreadLE univ k := by
  letI := M.t1
  apply (V.orbitSpreadLE_iff (whole X)).mpr
  intro x _
  have hh := h.orbit_le (point x)
  have he := C.domain_eq_smooth hs (le_whole (point x))
    (C.group_eq_of_period_zero_smooth hs hp (le_whole (point x)))
  rw [he, V.domain_point] at hh
  exact (sub_le_sub_left hh _).trans hd

variable (V C)

theorem spread_of_constant_summand (hw : V.weight = C.weight) (hs : M.Smooth)
    (hp : C.data.p (whole X) = 0) (hd : V.data.a (whole X) ≤ k) :
    (V.directSum C hw).OrbitSpreadLE univ k := by
  apply spread_of_constant_quotient (V.directSum_quotient_right C hw) hs hp
  have hi := V.directSum_domain_le C hw (whole X)
  omega

theorem spread_of_low_rank_constant_summand (hw : V.weight = C.weight) (hs : M.Smooth)
    (hp : C.data.p (whole X) = 0) (hr : r ≤ 3) :
    (V.directSum C hw).OrbitSpreadLE univ 1 :=
  V.spread_of_constant_summand C hw hs hp (V.domain_le_one_low_rank hr _)

theorem finiteOptima_of_orbitSpread (h : V.OrbitSpreadLE univ 1) : V.FiniteOptima :=
  fun A hA => V.finite_optima_of_componentOrbitSpread (h.mono (subset_univ A)).components hA

variable (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ)

theorem domainConclusion_compact_of_spread (hl : V.DomainLevel hs z Γ)
    (hk : M.ClassicallyCompact) (h : V.OrbitSpreadLE univ 1) :
    V.ChosenConclusion hΓ (V.hodgeSingular hΓ) :=
  V.domainConclusion_of_finiteOptima hs hΓ (V.domainGeometry_compact hs hΓ hl hk)
    (V.finiteOptima_of_orbitSpread h)

include hs in
theorem chosenImageNumerical_empty_of_constant_quotient (h : V.LocalHodgeQuotient C)
    (hp : C.data.p (whole X) = 0) (hd : V.data.a (whole X) - C.data.a (whole X) ≤ 1) :
    V.chosenImageNumerical hΓ = ∅ := by
  rw [V.chosenImageNumerical_eq, V.imageNumerical_empty_of_spread hs (spread_of_constant_quotient h hs hp hd)]

theorem domainConclusion_compact_of_constant_quotient (hl : V.DomainLevel hs z Γ)
    (hk : M.ClassicallyCompact) (h : V.LocalHodgeQuotient C)
    (hp : C.data.p (whole X) = 0) (hd : V.data.a (whole X) - C.data.a (whole X) ≤ 1) :
    V.ChosenConclusion hΓ (V.hodgeSingular hΓ) :=
  V.domainConclusion_compact_of_spread hs hΓ hl hk (spread_of_constant_quotient h hs hp hd)

/-- Only the moving summand has a lattice rank bound.
There is no restriction on the rank of the constant one. -/
theorem domainConclusion_compact_low_rank_summand (hw : V.weight = C.weight)
    {G : Subgroup (RationalChange (r + s))} (hG : (V.directSum C hw).monodromyGroup z ≤ G)
    (hl : (V.directSum C hw).DomainLevel hs z G) (hk : M.ClassicallyCompact)
    (hp : C.data.p (whole X) = 0) (hr : r ≤ 3) :
    (V.directSum C hw).chosenImageNumerical hG = ∅ ∧
      (V.directSum C hw).ChosenConclusion hG ((V.directSum C hw).hodgeSingular hG) := by
  have h := V.spread_of_low_rank_constant_summand C hw hs hp hr
  refine ⟨?_, (V.directSum C hw).domainConclusion_compact_of_spread hs hG hl hk h⟩
  rw [chosenImageNumerical_eq, imageNumerical_empty_of_spread _ hs h]

theorem constantVariation_period {w : ℤ} {b : Fin s → ℤ} {Q : Matrix (Fin s) (Fin s) ℚ}
    {B : Mat s} (hB : Polarized w b Q B) (Z : Subvariety X) :
    (constantVariation M w b Q B hB).data.p Z = 0 := by
  change (maxRank s ((constantVariation M w b Q B hB).periodTest (Z : Set X)) : ℤ) = 0
  rw [period_zero_of_fixed_flags _ _ (fun _ _ _ _ _ _ _ _ => rfl), Nat.cast_zero]

end ZilberPink.Coordinates.Variation
