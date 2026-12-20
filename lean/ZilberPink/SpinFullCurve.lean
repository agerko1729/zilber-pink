import ZilberPink.SpinFullMonodromy
import ZilberPink.SpinFullShift
import ZilberPink.SmoothOrbit

/-!
# Special points of moving rank-three systems on curves

The criterion applies before and after a Tate shift. The monodromy
dimension is three in arbitrary weight, since transport preserves the
form exactly.
-/

namespace ZilberPink.Coordinates.Variation

open Set Matrix Module
noncomputable section
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n}

theorem monodromyDimension_three_any_weight (V : Variation M 3) (hs : M.Smooth)
    {Y : Subvariety X} (hp : 0 < V.data.p Y) (z : X) : V.monodromyDimension z = 3 := by
  have hB := V.polarized z z (V.covers z)
  have hQ : ((V.Q z).map (algebraMap ℚ ℂ)).transpose = (V.Q z).map (algebraMap ℚ ℂ) :=
    congrArg (fun Q => Q.map (algebraMap ℚ ℂ)) hB.symmetric_three
  have hg : V.algebraicMonodromy z ⊆ formIsometries (V.Q z) := by
    apply matrixClosure_le _ (rational_formIsometries _)
    rintro _ ⟨γ,rfl⟩
    exact ⟨(V.transportChange γ).det_left_ne_zero,(pairing_isometry_iff _ _ _).mp (V.transportChange_isometry γ)⟩
  refine le_antisymm ?_ (V.monodromyDimension_ge_three hs hp z)
  refine (SpinFull.finrank_skew _ hB.form_unit hQ _ ?_).trans_eq SpinFull.card_three
  exact fun _ ht => lie_formIsometries (lieSpace_mono (V.rational_algebraicMonodromy z) (rational_formIsometries _) hg ht)

variable [T1Space X]

theorem special_point_iff_orbit_drop_curve (V : Variation M r) (hs : M.Smooth)
    (hd : sdim (whole X) ≤ 1) (hp : 0 < V.data.p (whole X)) (x : X) :
    point x ∈ V.data.special ↔ V.pointOrbitRank x < V.data.a (whole X) := by
  have hn : point x ≠ whole X := by
    intro he
    have h := V.period_point x
    rw [he] at h
    omega
  rw [←V.domain_point x]
  constructor
  · intro h
    exact V.domain_lt_of_special_smooth hs h (lt_of_le_of_ne (le_whole _) hn)
  intro h Y hY he
  have hwhole : Y = whole X := by
    by_contra hne
    have hm := sdim_strictMono (M.height_lt_top (whole X))
    have h₁ := hm hY
    have h₂ := hm (lt_of_le_of_ne (le_whole Y) hne)
    have h₀ : 0 ≤ sdim (point x) := Int.natCast_nonneg _
    omega
  subst Y
  exact h.ne (V.domain_eq_smooth hs (le_whole (point x)) he.symm)

theorem special_three_iff_shift_zero (V : Variation M 3) (hs : M.Smooth)
    (hd : sdim (whole X) ≤ 1) (hp : 0 < V.data.p (whole X)) (m : ℤ) (x : X) :
    point x ∈ V.data.special ↔ (V.tateShift m).pointOrbitRank x = 0 :=
  (V.special_point_iff_orbit_drop_curve hs hd hp x).trans (V.drop_three_iff hp m x)

end
end ZilberPink.Coordinates.Variation
