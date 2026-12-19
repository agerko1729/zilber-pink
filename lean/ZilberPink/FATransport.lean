import ZilberPink.FAContinuous
import ZilberPink.FMFiber

/-!
# Finite orbits of individual flat vectors

Finitely many vectors appear in any chosen marking.
The signed projection energies can be computed there.
-/

namespace ZilberPink.Coordinates.FixedPart

open Matrix Filter SplitAnalytic FiniteMonodromy

variable {r : ℕ} (a : Fin r → ℤ) (e : RationalChange r) (B : Mat r) (p : ℤ) (v : Vec r)

theorem project_transport : (projector a (e.l * B) p).mulVec v =
    e.l.mulVec ((projector a B p).mulVec (e.v.mulVec v)) := by
  have he : e.l⁻¹ = e.v := by
    conv_rhs => rw [← one_mul e.v, ← e.l.nonsing_inv_mul (isUnit_iff_ne_zero.mpr e.det_left_ne_zero),
      mul_assoc, e.lv, mul_one]
  simp only [projector, op, Matrix.mul_inv_rev, he, mulVec_mulVec, mul_assoc]

theorem component_transport : hodgeComponent a (e.l * B) v p =
    e.l.mulVec (hodgeComponent a B (e.v.mulVec v) p) := by
  rw [component_eq, component_eq, mulVec_sub, project_transport, project_transport]

theorem energy_transport {w : ℤ} {Q P : Matrix (Fin r) (Fin r) ℚ}
    (h : ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing P v u) :
    energy w p Q (e.l.mulVec v) = energy w p P v := by
  have hr : e.l.map (starRingEnd ℂ) = e.l := by
    ext i j
    obtain ⟨q, hq⟩ := e.l_rat i j
    simp [← hq]
  have he : star (e.l.mulVec v) = (e.l.map (starRingEnd ℂ)).mulVec (star v) :=
    funext fun i => (starRingEnd ℂ).map_mulVec e.l v i
  rw [energy, he, hr, h, energy]

end ZilberPink.Coordinates.FixedPart

namespace ZilberPink.Coordinates.Variation

open Set Filter SplitAnalytic FiniteMonodromy FixedPart
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x y z : X} {v : Vec r}

def FiniteMonodromyOrbit (z : X) (v : Vec r) : Prop :=
  ((fun e : RationalChange r => e.l.mulVec v) '' (V.monodromyGroup z : Set (RationalChange r))).Finite

noncomputable def transportedProjection (γ : Path (M.point x) (M.point z)) (v : Vec r) (p : ℤ) : Vec r :=
  (projector V.label (V.transportedFrame γ).val p).mulVec v

theorem transportedProjection_eq (γ : Path (M.point x) (M.point z)) (v : Vec r) (p : ℤ) :
    V.transportedProjection γ v p = (V.transportChange γ).l.mulVec
      ((projector V.label (V.H x x) p).mulVec ((V.transportChange γ).v.mulVec v)) :=
  project_transport ..

theorem transported_energy_eq (γ : Path (M.point x) (M.point z)) (v : Vec r) (p : ℤ) :
    energy V.weight p (V.Q z) (V.transportedProjection γ v p) =
      energy V.weight p (V.Q x) ((projector V.label (V.H x x) p).mulVec ((V.transportChange γ).v.mulVec v)) := by
  rw [V.transportedProjection_eq]
  exact energy_transport _ _ _ (V.transportChange_isometry γ)

theorem marked_projection_energy (γ : Path (M.point x) (M.point z)) (v : Vec r) (p : ℤ) (y : X) :
    energy V.weight p (V.Q z) ((projector V.label ((V.transportChange γ).l * V.H x y) p).mulVec v) =
      energy V.weight p (V.Q x) ((projector V.label (V.H x y) p).mulVec ((V.transportChange γ).v.mulVec v)) := by
  rw [project_transport]
  exact energy_transport _ _ _ (V.transportChange_isometry γ)

theorem projection_from_center (hy : y ∈ V.connectedPatch x) (η : Path (M.point y) (M.point z)) :
    ∃ γ : Path (M.point x) (M.point z), ∀ v p, V.transportedProjection η v p =
      (projector V.label ((V.transportChange γ).l * V.H x y) p).mulVec v := by
  obtain ⟨δ, he⟩ := V.exists_transition_path hy (V.mem_connectedPatch y)
  let γ := δ.symm.trans η
  have h : V.transportChange η = V.transportChange γ * V.transition (V.connectedPatch_subset x hy) (V.covers y) := by
    rw [show γ = δ.symm.trans η from rfl, V.transportChange_trans_mul, V.transportChange_symm,
      ← he, inv_mul_cancel_right]
  refine ⟨γ, fun v p => proj_eq (V.polarized_transportedFrame η).basis
    (V.polarized_in_marking γ (V.connectedPatch_subset x hy)).basis ?_ p v⟩
  exact V.transported_piece_of_transition _ γ η h

variable [IrreducibleSpace X]

theorem finite_transported_vectors (hv : V.FiniteMonodromyOrbit z v) (x : X) :
    (range (fun γ : Path (M.point x) (M.point z) => (V.transportChange γ).v.mulVec v)).Finite := by
  letI := M.pathConnected_points
  let δ := PathConnectedSpace.somePath (M.point x) (M.point z)
  apply (hv.image (V.transportChange δ).v.mulVec).subset
  rintro _ ⟨γ, rfl⟩
  let e := V.transportChange (γ.symm.trans δ)
  refine ⟨e.l.mulVec v, ⟨e, ⟨γ.symm.trans δ, rfl⟩, rfl⟩, ?_⟩
  change (V.transportChange δ).v.mulVec ((V.transportChange (γ.symm.trans δ)).l.mulVec v) = _
  rw [V.transportChange_trans_mul, V.transportChange_symm, RationalChange.mul_l,
    RationalChange.inv_l, Matrix.mulVec_mulVec, ← mul_assoc, (V.transportChange δ).vl, one_mul]

theorem continuousAt_marked_projection (hs : M.Smooth) (x : X) (v : Vec r) (p : ℤ) :
    ContinuousAt (fun t => (projector V.label (V.H x (M.value t)) p).mulVec v) (M.point x) := by
  obtain ⟨C, hc, he⟩ := V.exists_continuousAt_flagFrame hs (V.covers x)
  have hp : ∀ᶠ t in 𝓝 (M.point x), Polarized V.weight V.label (V.Q x) (V.H x (M.value t)) :=
    (M.eventually_point_iff x _).mpr ((V.openPatch x x (V.covers x)).mono fun _ h => V.polarized _ _ h)
  exact continuousAt_mulVec (continuousAt_projector hc he hp p) continuousAt_const

end ZilberPink.Coordinates.Variation
