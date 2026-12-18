import ZilberPink.IntegralChange
import ZilberPink.LatticeTransport

/-!
# Parallel transport and the polarization

Transport the lattice basis by lifting a path. Near each
parameter, change of marking identifies the transported basis
with the one at that parameter. Thus the pairing of any two
transported vectors is locally constant along the path.
-/

namespace ZilberPink.Coordinates.Variation

open Filter unitInterval
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x y z : M.Points}

/-- Parallel transport in the preferred endpoint markings. -/
noncomputable def transportChange (γ : Path x y) : RationalChange r :=
  RationalChange.ofLattice (V.latticeTransport γ)

theorem transportChange_integral (γ : Path x y) : (V.transportChange γ).integral :=
  RationalChange.ofLattice_integral _

theorem transportChange_trans (γ : Path x y) (η : Path y z) :
    V.transportChange (γ.trans η) = (V.transportChange η).comp (V.transportChange γ) := by
  rw [transportChange, latticeTransport_trans, RationalChange.ofLattice_trans]
  rfl

/-- Columns of the lifted lattice basis at an intermediate time. -/
noncomputable def liftMatrix (γ : Path x y) (t : I) : Matrix (Fin r) (Fin r) ℤ :=
  fun i j => V.lifted γ (Pi.single j 1) t i

variable (γ : Path x y)

@[simp] theorem liftMatrix_zero : V.liftMatrix γ 0 = 1 := by
  ext i j
  simp [liftMatrix, Pi.single_apply, Matrix.one_apply]

@[simp] theorem liftMatrix_one :
    V.liftMatrix γ 1 = LinearMap.toMatrix' (V.latticeTransport γ).toLinearMap := by
  ext i j
  simp [liftMatrix, LinearMap.toMatrix'_apply]

theorem liftMatrix_near_in (t : I) (i : X) (hi : M.value (γ t) ∈ V.patch i) :
    ∀ᶠ u in 𝓝 t, M.value (γ u) ∈ V.patch i ∧
      V.change i (M.value (γ u)) (M.value (γ u)) * V.liftMatrix γ u =
        V.change i (M.value (γ t)) (M.value (γ t)) * V.liftMatrix γ t := by
  have hp := V.lifted_near_in γ 0 t i hi
  have he := eventually_all.mpr fun j : Fin r => V.lifted_near_in γ (Pi.single j 1) t i hi
  filter_upwards [hp, he] with u hu heq
  refine ⟨hu.1, ?_⟩
  ext a b
  exact congrFun (heq b).2 a

/-- The pairing is flat for the actual Mathlib path lift. -/
theorem transportChange_isometry (a b : Vec r) :
    pairing (V.Q (M.value y)) ((V.transportChange γ).l.mulVec a)
      ((V.transportChange γ).l.mulVec b) = pairing (V.Q (M.value x)) a b := by
  let P := fun t : I => M.value (γ t)
  let A := fun t => (V.liftMatrix γ t).map (Int.castRingHom ℂ)
  let g := fun t => pairing (V.Q (P t)) ((A t).mulVec a) ((A t).mulVec b)
  have h : IsLocallyConstant g := by
    refine (IsLocallyConstant.iff_eventually_eq g).mpr fun t => ?_
    filter_upwards [V.liftMatrix_near_in γ t (P t) (V.covers _)] with u hu
    have he : V.change (P t) (P u) (P u) * V.liftMatrix γ u = V.liftMatrix γ t := by
      simpa only [P, V.id_change _ _ (V.covers _), one_mul] using hu.2
    have he' := congrArg (fun U : Matrix (Fin r) (Fin r) ℤ => U.map (Int.castRingHom ℂ)) he
    dsimp only at he'
    rw [Matrix.map_mul] at he'
    have hQ := V.isometry (P t) (P u) (P u) hu.1 (V.covers _) ((A u).mulVec a) ((A u).mulVec b)
    dsimp only [A] at hQ
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, he'] at hQ
    exact hQ.symm
  have hA : A 0 = 1 := by simp [A]
  have hB : A 1 = (V.transportChange γ).l := by simp [A, transportChange, RationalChange.ofLattice]
  simpa only [g, hA, hB, P, Path.source, Path.target, Matrix.one_mulVec] using
    h.apply_eq_of_preconnectedSpace 1 0

/-- For a path inside one patch, only changes at the two endpoints
are needed to calculate the transport in the preferred markings. -/
theorem transportChange_in {i : X} (hi : ∀ t, M.value (γ t) ∈ V.patch i)
    (hx : M.value x ∈ V.patch i) (hy : M.value y ∈ V.patch i) :
    V.transportChange γ = (V.transition (V.covers _) hy).comp (V.transition hx (V.covers _)) := by
  let g := fun t : I => V.change i (M.value (γ t)) (M.value (γ t)) * V.liftMatrix γ t
  have h : IsLocallyConstant g := (IsLocallyConstant.iff_eventually_eq g).mpr
    fun t => (V.liftMatrix_near_in γ t i (hi t)).mono fun _ hu => hu.2
  have he := h.apply_eq_of_preconnectedSpace 1 0
  simp only [g, Path.source, Path.target, liftMatrix_zero, liftMatrix_one, mul_one] at he
  have he' := congrArg (fun U => V.change (M.value y) i (M.value y) * U) he
  dsimp only at he'
  rw [← mul_assoc, V.cocycle _ _ _ _ (V.covers _) hy (V.covers _),
    V.id_change _ _ (V.covers _), one_mul] at he'
  apply RationalChange.eq_of_left_eq
  change (LinearMap.toMatrix' (V.latticeTransport γ).toLinearMap).map _ = _
  rw [he', Matrix.map_mul]
  rfl

end ZilberPink.Coordinates.Variation
