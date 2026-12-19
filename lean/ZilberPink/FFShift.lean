import ZilberPink.FFKernel
import ZilberPink.CFTransfer

/-!
# A constant shift of orbit ranks on every subvariety

The negative adjoint weights of an invariant kernel have
locally constant total dimension. Classical connectedness of
the whole base then gives one shift. Taking maxima works for
singular subvarieties and uses no preferred generic points.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {W : Variation M s}

theorem orbit_shift_of_points {c : ℤ} (h : ∀ x, V.pointOrbitRank x - W.pointOrbitRank x = c)
    (Z : Subvariety X) : V.data.a Z = W.data.a Z + c := by
  obtain ⟨u, hu, heu⟩ := (V.domain_isGreatest Z).1
  obtain ⟨v, hv, hev⟩ := (W.domain_isGreatest Z).1
  have hl := (W.domain_isGreatest Z).2 ⟨u, hu, rfl⟩
  have hr := (V.domain_isGreatest Z).2 ⟨v, hv, rfl⟩
  have h₁ := h u
  have h₂ := h v
  omega

theorem LocalFixedProjection.point_shift (h : V.LocalFixedProjection W) (hs : M.Smooth) (x : X) :
    V.pointOrbitRank x - W.pointOrbitRank x = V.data.a (whole X) - W.data.a (whole X) := by
  letI := M.pathConnected_points
  let f := fun u : M.Points => V.pointOrbitRank (M.value u) - W.pointOrbitRank (M.value u)
  have hc : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun u => ?_
    obtain ⟨i, j, L, K, hn⟩ := h (M.value u)
    exact (M.eventually_point_iff (M.value u) _).mpr (near_increment_eq_of_fixed hs hn)
  have he (y : X) : V.pointOrbitRank y - W.pointOrbitRank y = V.pointOrbitRank x - W.pointOrbitRank x :=
    hc.apply_eq_of_preconnectedSpace (M.point y) (M.point x)
  have ha := orbit_shift_of_points he (whole X)
  omega

/-- The shift in the power realization is forced by the two
ranks on the whole source. -/
theorem LocalFixedProjection.shift (h : V.LocalFixedProjection W) (hs : M.Smooth) (Z : Subvariety X) :
    V.data.a Z = W.data.a Z + (V.data.a (whole X) - W.data.a (whole X)) :=
  orbit_shift_of_points (h.point_shift hs) Z

theorem LocalFixedHodgeQuotient.shift (h : V.LocalFixedHodgeQuotient W) (hs : M.Smooth)
    (Z : Subvariety X) : V.data.a Z = W.data.a Z + (V.data.a (whole X) - W.data.a (whole X)) :=
  h.fixedProjection.shift hs Z

theorem LocalFixedProjection.optima_eq (h : V.LocalFixedProjection W) (hs : M.Smooth)
    (A : Set (Subvariety X)) : optima V.data.e A = optima W.data.e A := by
  apply optima_shift (V.data.a (whole X) - W.data.a (whole X))
  intro Z _
  change V.data.a Z - sdim Z = (W.data.a Z - sdim Z) + _
  have he := h.shift hs Z
  omega

theorem LocalFixedProjection.finiteOptima_iff (h : V.LocalFixedProjection W) (hs : M.Smooth) :
    V.FiniteOptima ↔ W.FiniteOptima := by
  unfold FiniteOptima
  simp only [h.optima_eq hs]

end ZilberPink.Coordinates.Variation
