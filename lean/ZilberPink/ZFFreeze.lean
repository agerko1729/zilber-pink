import ZilberPink.ZFAxis
import ZilberPink.ZFRepeat
import ZilberPink.CurveCriterion

/-!
# Dimension drop after freezing one fiber
-/

namespace ZilberPink.Coordinates.Variation

open Set HodgeSum

variable {X : Type} [TopologicalSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (u : X)

noncomputable def frozenPair : Variation M (r + r) :=
  (V.pullback (M.regular_const M u)).directSum V rfl

theorem rightAxis_repeated : V.rightAxis V rfl u = ⊥ := by
  apply le_bot_iff.mp
  intro T ht
  have he := (V.mem_rightAxis V rfl u T).mp ht
  have hk := equal_projections (V.polarized u u (V.covers u)).basis he
  rw [(projLeft r r).l_eq (project_left 0 T), (projRight r r).l_eq (project_right 0 T)] at hk
  exact hk.symm

theorem frozenPair_point : (V.frozenPair u).pointOrbitRank u = V.pointOrbitRank u := by
  change (V.directSum V rfl).pointOrbitRank u = _
  have h := V.directSum_point_increment V rfl u
  rw [V.rightAxis_repeated u] at h
  exact sub_eq_zero.mp (h.trans (by simp [Filtered.rank]))

theorem freeze_transport (x : X) (γ : Path (M.point x) (M.point x)) :
    ((V.pullback (M.regular_const M u)).transportChange γ).l = 1 := by
  let f := M.regular_const M u
  have he : f.onPath γ = Path.refl (M.point u) := by apply Path.ext; rfl
  rw [V.pullback_transportChange f, he, V.transportChange_refl_l]

variable [IrreducibleSpace X] {hs : M.Smooth} {z : X}

theorem frozenPair_orbit (h : V.FullMonodromyLie hs z) :
    (V.frozenPair u).data.a (whole X) = V.pointOrbitRank u + V.data.a (whole X) := by
  let f := M.regular_const M u
  let C := V.pullback f
  obtain ⟨x, _, he⟩ := (C.domain_isGreatest (whole X)).1
  have ha : C.data.a (whole X) = V.pointOrbitRank u := he.symm.trans (V.pullback_pointOrbitRank f x)
  change (C.directSum V rfl).data.a (whole X) = _
  rw [directSum_generic_additive (V := V) C rfl h (V.freeze_transport u), ha]

end ZilberPink.Coordinates.Variation
