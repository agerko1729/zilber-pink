import Mathlib.LinearAlgebra.Matrix.ToLin
import ZilberPink.TransportChart

/-!
# Extending a lattice isomorphism to complex coefficients

The inverse in the change of marking is obtained from the
inverse lattice isomorphism. Composition agrees with composition
of the two transports, including the order of their matrices.
-/

namespace ZilberPink.Coordinates.RationalChange

variable {r : ℕ}

/-- Integral linear automorphisms in standard coordinates. -/
abbrev LatticeIso (r : ℕ) := (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)

theorem eq_of_left_eq {e f : RationalChange r} (h : e.l = f.l) : e = f := by
  have hv : e.v = f.v := by
    calc
      e.v = e.v * (f.l * f.v) := by rw [f.lv, mul_one]
      _ = f.v := by rw [← h, ← mul_assoc, e.vl, one_mul]
  cases e
  cases f
  cases h
  cases hv
  rfl

private theorem inv_matrix (e : LatticeIso r) :
    LinearMap.toMatrix' e.toLinearMap * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
  rw [← LinearMap.toMatrix'_comp, show e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id from
    LinearMap.ext fun v => e.apply_symm_apply v, LinearMap.toMatrix'_id]

/-- Complexification of an invertible integral matrix. -/
noncomputable def ofLattice (e : LatticeIso r) : RationalChange r where
  l := (LinearMap.toMatrix' e.toLinearMap).map (Int.castRingHom ℂ)
  v := (LinearMap.toMatrix' e.symm.toLinearMap).map (Int.castRingHom ℂ)
  lv := by rw [← Matrix.map_mul, inv_matrix]; simp
  vl := by
    have hi := inv_matrix e.symm
    rw [LinearEquiv.symm_symm] at hi
    rw [← Matrix.map_mul, hi]
    simp
  l_rat i j := ⟨LinearMap.toMatrix' e.toLinearMap i j, by simp⟩
  v_rat i j := ⟨LinearMap.toMatrix' e.symm.toLinearMap i j, by simp⟩

theorem ofLattice_integral (e : LatticeIso r) : (ofLattice e).integral :=
  ⟨fun i j => ⟨LinearMap.toMatrix' e.toLinearMap i j, rfl⟩,
    fun i j => ⟨LinearMap.toMatrix' e.symm.toLinearMap i j, rfl⟩⟩

theorem ofLattice_trans (e f : LatticeIso r) :
    ofLattice (e.trans f) = (ofLattice f).comp (ofLattice e) := by
  apply eq_of_left_eq
  change (LinearMap.toMatrix' (f.toLinearMap.comp e.toLinearMap)).map _ = _
  rw [LinearMap.toMatrix'_comp, Matrix.map_mul]
  rfl

theorem ofLattice_refl_act (A : Mat r) :
    (ofLattice (LinearEquiv.refl ℤ (Fin r → ℤ))).act A = A := by
  simp [act, ofLattice, LinearMap.toMatrix'_id]

end ZilberPink.Coordinates.RationalChange
