import ZilberPink.IsometricTransport

/-!
# Parallel transport at intermediate times

The columns of the lifted basis form an integral change of
marking at every time. In the marking of a fixed point on the
path these changes are constant on a neighborhood of its time.
-/

namespace ZilberPink.Coordinates.Variation

open Filter unitInterval
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x y : M.Points} (γ : Path x y)

private theorem liftMatrix_near (t : I) :
    ∀ᶠ u in 𝓝 t, ∃ h : M.value (γ u) ∈ V.patch (M.value (γ t)),
      (V.transition h (V.covers _)).l * (V.liftMatrix γ u).map (Int.castRingHom ℂ) =
        (V.liftMatrix γ t).map (Int.castRingHom ℂ) := by
  filter_upwards [V.liftMatrix_near_in γ t (M.value (γ t)) (V.covers _)] with u hu
  refine ⟨hu.1, ?_⟩
  change (V.change _ _ _).map (Int.castRingHom ℂ) * _ = _
  rw [← Matrix.map_mul, hu.2, V.id_change _ _ (V.covers _), one_mul]

private theorem exists_integral_lift (t : I) :
    ∃ e : RationalChange r, e.l = (V.liftMatrix γ t).map (Int.castRingHom ℂ) ∧ e.integral := by
  let A := fun t => (V.liftMatrix γ t).map (Int.castRingHom ℂ)
  let P := fun t => ∃ e : RationalChange r, e.l = A t ∧ e.integral
  have hp : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq P).mpr fun s => ?_
    filter_upwards [V.liftMatrix_near γ s] with u hu
    obtain ⟨h, he⟩ := hu
    let f := V.transition h (V.covers _)
    have hf : f.integral := V.transition_integral h (V.covers _)
    change f.l * A u = A s at he
    apply propext
    constructor
    · rintro ⟨e, he', hi⟩
      refine ⟨f.comp e, ?_, RationalChange.integral_comp hf hi⟩
      change f.l * e.l = A s
      rw [he', he]
    · rintro ⟨e, he', hi⟩
      have hr : f.reverse.integral := ⟨hf.2, hf.1⟩
      refine ⟨f.reverse.comp e, ?_, RationalChange.integral_comp hr hi⟩
      change f.v * e.l = A u
      rw [he', ← he, ← mul_assoc, f.vl, one_mul]
  change P t
  rw [hp.apply_eq_of_preconnectedSpace t 0]
  refine ⟨RationalChange.ofLattice (LinearEquiv.refl ℤ (Fin r → ℤ)), ?_,
    RationalChange.ofLattice_integral _⟩
  simp [A, RationalChange.ofLattice, LinearMap.toMatrix'_id]

/-- Transport from the initial point to time `t`, in the preferred
marking there. Its left matrix uniquely determines the change. -/
noncomputable def transportAlong (t : I) : RationalChange r :=
  (V.exists_integral_lift γ t).choose

theorem transportAlong_l (t : I) :
    (V.transportAlong γ t).l = (V.liftMatrix γ t).map (Int.castRingHom ℂ) :=
  (V.exists_integral_lift γ t).choose_spec.1

theorem transportAlong_integral (t : I) : (V.transportAlong γ t).integral :=
  (V.exists_integral_lift γ t).choose_spec.2

@[simp] theorem transportAlong_zero :
    V.transportAlong γ 0 = RationalChange.ofLattice (LinearEquiv.refl ℤ (Fin r → ℤ)) := by
  apply RationalChange.eq_of_left_eq
  simp [V.transportAlong_l, RationalChange.ofLattice, LinearMap.toMatrix'_id]

@[simp] theorem transportAlong_one : V.transportAlong γ 1 = V.transportChange γ := by
  apply RationalChange.eq_of_left_eq
  rw [V.transportAlong_l, V.liftMatrix_one]
  rfl

/-- Identifying the preferred markings by one atlas transition
identifies the actual path transports to all nearby times. -/
theorem transportAlong_near (t : I) :
    ∀ᶠ u in 𝓝 t,
      let a := M.value (γ t)
      let b := M.value (γ u)
      ∃ h : b ∈ V.patch a, (V.transition h (V.covers b)).comp (V.transportAlong γ u) =
        V.transportAlong γ t := by
  filter_upwards [V.liftMatrix_near γ t] with u hu
  obtain ⟨h, he⟩ := hu
  refine ⟨h, RationalChange.eq_of_left_eq ?_⟩
  change (V.transition h (V.covers _)).l * (V.transportAlong γ u).l = (V.transportAlong γ t).l
  rwa [V.transportAlong_l, V.transportAlong_l]

end ZilberPink.Coordinates.Variation
