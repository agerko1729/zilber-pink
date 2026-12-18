import ZilberPink.DetectorTransport
import ZilberPink.DetectorPairing
import ZilberPink.TransportChart

/-!
# Isometry orbits of individual integral tensors

An orbit is specified in two fixed lattice markings independently
of the point under test. Its self-pairing is constant. This does
not assert Zariski closedness, which is a separate global hypothesis.
-/

namespace ZilberPink.Coordinates

open Set

namespace Tensor

variable {r m k : ℕ} {Q P : Matrix (Fin r) (Fin r) ℚ} {v u : Word r m k → ℂ}

/-- All copies of the reference tensor under integral isometries into
the reference lattice. The inverse matrix acts on the reference vector. -/
def copies (Q P : Matrix (Fin r) (Fin r) ℚ) (v : Word r m k → ℂ) :
    Set (Word r m k → ℂ) :=
  {u | ∃ e : RationalChange r, e.integral ∧
    (∀ z t, pairing Q (e.l.mulVec z) (e.l.mulVec t) = pairing P z t) ∧
    u = (rho m k e.v).mulVec v}

theorem integral_of_copy (hv : IntegralVec v) (h : u ∈ copies Q P v) : IntegralVec u := by
  obtain ⟨e, he, _, rfl⟩ := h
  exact hv.mulVec (rho_integral _ _ he.2)

theorem pair_of_copy (h : u ∈ copies Q P v) : pair m k P u u = pair m k Q v v := by
  obtain ⟨e, _, he, hu⟩ := h
  have hr : (rho m k e.l).mulVec u = v := by
    rw [hu, Matrix.mulVec_mulVec, ← rho_mul, e.lv, rho_one, Matrix.one_mulVec]
  rw [← pair_isometry m k he, hr]

end Tensor

namespace Variation

open Tensor

variable {X : Type} [TopologicalSpace X] {n r m k : ℕ} {M : ProjectiveModel X n}
variable (V : Variation M r) {i j x y : X}

/-- Test for the tensor to have equal Hodge indices in every degree. -/
def orbitLocus (i : X) (v : Word r m k → ℂ) : Set X :=
  {y | ∃ j, y ∈ V.patch j ∧ ∃ u ∈ copies (V.Q i) (V.Q j) v,
    Balanced V.weight V.label (V.H j y) u}

/-- The tensor condition in any chosen patch through the point. -/
theorem mem_transported_iff_tensor (hx : x ∈ V.patch i) (hy : y ∈ V.patch j)
    (d : LineDetector (V.markedGroup i x)) :
    y ∈ V.transported i (V.markedGroup i x) ↔
      ∃ u ∈ copies (V.Q i) (V.Q j) d.v, Balanced V.weight V.label (V.H j y) u := by
  have hc (e : RationalChange r) (he : e.integral) :=
    d.containment_iff e he (V.markedGroup_rational hx) (V.polarized i x hx).basis
      (torus_le_pointGroup V.weight V.label (V.H i x)) (V.polarized j y hy)
  rw [V.mem_transported_iff hy]
  constructor
  · rintro ⟨e, he, hp, hg⟩
    exact ⟨d.vector e, ⟨e, he, hp, rfl⟩, (hc e he).mp hg⟩
  · rintro ⟨_, ⟨e, he, hp, rfl⟩, hu⟩
    exact ⟨e, he, hp, (hc e he).mpr hu⟩

/-- The reference vector itself satisfies the Hodge condition. -/
theorem balanced_detector (hx : x ∈ V.patch i) (d : LineDetector (V.markedGroup i x)) :
    Balanced V.weight V.label (V.H i x) d.v := by
  let e := V.transition hx hx
  have hl : e.l = 1 := by simp [e, transition, V.id_change i x hx]
  have hv : e.v = 1 := by simp [e, transition, V.id_change i x hx]
  have h : MapsTo e.act (V.markedGroup i x) (V.markedGroup i x) := by
    intro T hT
    simpa only [RationalChange.act, hl, hv, one_mul, mul_one] using hT
  have hh := (d.containment_iff e (V.transition_integral hx hx)
    (V.markedGroup_rational hx) (V.polarized i x hx).basis
    (torus_le_pointGroup V.weight V.label (V.H i x)) (V.polarized i x hx)).mp h
  simpa only [LineDetector.vector, hv, rho_one, Matrix.one_mulVec] using hh

theorem transported_eq_orbitLocus (hx : x ∈ V.patch i)
    (d : LineDetector (V.markedGroup i x)) :
    V.transported i (V.markedGroup i x) = V.orbitLocus i d.v := by
  ext y
  constructor
  · intro h
    exact ⟨y, V.covers y, (V.mem_transported_iff_tensor hx (V.covers y) d).mp h⟩
  · rintro ⟨j, hj, h⟩
    exact (V.mem_transported_iff_tensor hx hj d).mpr h

/-- A global algebraicity input. The topology on the base is Zariski. -/
def ClosedTensorOrbits : Prop :=
  ∀ (i x : X), x ∈ V.patch i → ∀ (m k : ℕ) (v : Word r m k → ℂ),
    IntegralVec v → v ≠ 0 → Balanced V.weight V.label (V.H i x) v →
    IsClosed (V.orbitLocus i v)

theorem closedTransported_of_tensorOrbits (h : V.ClosedTensorOrbits) :
    V.ClosedTransported := by
  intro i x hx
  obtain ⟨d⟩ := exists_lineDetector (V.markedGroup_rational hx)
  rw [V.transported_eq_orbitLocus hx d]
  exact h i x hx d.m d.k d.v d.integral d.ne (V.balanced_detector hx d)

end Variation
end ZilberPink.Coordinates
