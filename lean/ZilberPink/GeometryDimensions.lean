import ZilberPink.Curve
import ZilberPink.FlatFlag
import ZilberPink.GlobalOrbit
import ZilberPink.PeriodSource

/-!
# Dimension estimates for nested special pairs

Strict enlargement of a special subvariety increases orbit dimension
on a covered variety. This suffices in codimension one. Zero period
rank on the larger variety would force equality of group dimensions,
so on a curve a strict enlargement must have full period rank.
-/

namespace ZilberPink.Coordinates

open Set

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

theorem ProjectiveModel.analyticCover_singleton (M : ProjectiveModel X n) (x : X) :
    AnalyticCover M {x} := by
  obtain ⟨j, hj⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! h
    exact M.nonzero x (funext h)
  let C : ConnectedPlotCover {x} :=
    { index := Unit
      chart := fun _ => ⟨0, fun _ => x, univ⟩
      union_eq := by simp
      connected := fun _ _ => .refl }
  have hp : M.Plot (fun _ : Vec 0 => x) := ⟨j, .of_forall (fun _ => hj), analyticAt_const⟩
  exact ⟨C, fun _ => ⟨isOpen_univ, isConnected_univ, fun _ _ => hp⟩⟩

variable [IrreducibleSpace X]

/-- On a curve the whole-base cover suffices for every subvariety. -/
theorem ProjectiveModel.analyticCover_of_dim_le_one (hs : M.Smooth)
    (hd : sdim (whole X) ≤ 1) (hc : AnalyticCover M univ) (Y : Subvariety X) :
    AnalyticCover M (Y : Set X) := by
  by_cases h : Y = whole X
  · subst Y
    exact hc
  letI := M.t1
  obtain ⟨x, rfl⟩ := eq_point_of_lt_curve hs.1 hd h
  exact M.analyticCover_singleton x

namespace Variation

variable (V : Variation M r) {Z Y : Subvariety X}

theorem period_pos_of_special (hc : AnalyticCover M (Y : Set X))
    (hZ : Z ∈ V.data.special) (hZY : Z < Y) : 0 < V.data.p Y := by
  have hp : 0 ≤ V.data.p Y := Int.natCast_nonneg _
  exact lt_of_le_of_ne hp fun he =>
    hZ Y hZY (V.group_eq_of_period_zero hc he.symm hZY.le).symm

/-- An integral strict orbit-rank increase suffices in codimension one. -/
theorem codim_of_le_one (hc : AnalyticCover M (Y : Set X)) (hZ : Z ∈ V.data.special)
    (hZY : Z < Y) (hd : sdim Y - sdim Z ≤ 1) :
    sdim Y - sdim Z ≤ V.data.a Y - V.data.a Z := by
  have ha := V.domain_lt_of_special hc hZ hZY
  omega

/-- Both inequalities of Lemma 9.2 for a larger subvariety of
dimension at most one in a smooth base of any dimension. -/
theorem bounds_of_dim_le_one (hs : M.Smooth) (hc : AnalyticCover M (Y : Set X))
    (hZ : Z ∈ V.data.special) (hZY : Z < Y) (hd : sdim Y ≤ 1) :
    sdim Y - V.data.p Y ≤ sdim Z - V.data.p Z ∧
      sdim Y - sdim Z ≤ V.data.a Y - V.data.a Z := by
  have hp := V.period_pos_of_special hc hZ hZY
  have hz := V.period_le_source hs Z
  have hdZ : 0 ≤ sdim Z := Int.natCast_nonneg _
  exact ⟨by omega, V.codim_of_le_one hc hZ hZY (by omega)⟩

/-- The remaining cases require a fiber estimate only below full
period rank in dimension at least two, and an orbit estimate only
in codimension at least two. -/
theorem geometry_of_remaining_bounds (hs : M.Smooth)
    (hcover : ∀ Y : Subvariety X, AnalyticCover M (Y : Set X))
    (hf : ∀ Z Y : Subvariety X, Z ∈ V.data.special → Z < Y →
      2 ≤ sdim Y → V.data.p Y < sdim Y → sdim Y - V.data.p Y ≤ sdim Z - V.data.p Z)
    (hd : ∀ Z Y : Subvariety X, Z ∈ V.data.special → Z < Y →
      2 ≤ sdim Y - sdim Z → sdim Y - sdim Z ≤ V.data.a Y - V.data.a Z) :
    Geometry V := by
  apply V.geometry_of_covers hcover
  · intro Z Y hZ hZY
    rcases eq_or_lt_of_le hZY with rfl | hlt
    · exact le_rfl
    by_cases hdim : sdim Y ≤ 1
    · exact (V.bounds_of_dim_le_one hs (hcover Y) hZ hlt hdim).1
    by_cases hp : V.data.p Y < sdim Y
    · exact hf Z Y hZ hlt (by omega) hp
    have hz := V.period_le_source hs Z
    omega
  · intro Z Y hZ hZY
    rcases eq_or_lt_of_le hZY with rfl | hlt
    · simp
    by_cases hdim : sdim Y - sdim Z ≤ 1
    · exact V.codim_of_le_one (hcover Y) hZ hlt hdim
    exact hd Z Y hZ hlt (by omega)

/-- In source dimension at most one, a connected analytic cover of
the base gives all three geometric comparisons in arbitrary rank. -/
theorem geometry_of_dim_le_one (hs : M.Smooth) (hd : sdim (whole X) ≤ 1)
    (hc : AnalyticCover M univ) : Geometry V := by
  have hle (Y : Subvariety X) : sdim Y ≤ 1 :=
    ((sdim_strictMono hs.1).monotone (le_whole Y)).trans hd
  apply V.geometry_of_remaining_bounds hs (ProjectiveModel.analyticCover_of_dim_le_one hs hd hc)
  · intro Z Y _ _ hdim _
    have hy := hle Y
    omega
  · intro Z Y _ _ hdim
    have hy := hle Y
    have hz : 0 ≤ sdim Z := Int.natCast_nonneg _
    omega

end Variation
end ZilberPink.Coordinates
