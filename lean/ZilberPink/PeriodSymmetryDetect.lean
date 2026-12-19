import ZilberPink.PeriodSymmetryWord

/-!
# The assertion detected by a bounded tensor survives a change of marking
-/

namespace ZilberPink.Coordinates.PeriodSymmetry

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open Tensor Twist
variable {B : Mat r} {u : Word r 2 1 → ℂ} {A : Set (RationalChange r)}

def Detects (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (A : Set (RationalChange r)) (u : Word r 2 1 → ℂ) :=
  Supported w u ∧ ∀ B, Polarized w a Q B → Balanced w a B u → ∃ e ∈ A, Fixes a B e

theorem Detects.change (h : Detects w a Q A u) (f : RationalChange r) (hf : f ∈ isometries Q)
    (ha : ∀ e ∈ A, f * e * f⁻¹ ∈ A) : Detects w a Q A ((rho 2 1 f.l).mulVec u) := by
  refine ⟨supported_mulVec _ h.1,fun B hB hb => ?_⟩
  let C := (f⁻¹).l * B
  have hC : Polarized w a Q C := hB.of_rational_isometry hB f⁻¹ ((isometries Q).inv_mem hf)
  have hv := hb.change (C := C) (b := a) f⁻¹ hB.basis hC.basis (fun p => (columnSpace_mul ..).symm)
  rw [mulVec_mulVec,← rho_mul,RationalChange.inv_l,f.vl,rho_one,one_mulVec] at hv
  obtain ⟨e,he,hf'⟩ := h.2 C hC hv
  refine ⟨_,ha e he,hf'.conjugate fun p => ?_⟩
  have hh : f.l * C = B := by rw [show C = f.v * B from rfl,← mul_assoc,f.lv,one_mul]
  exact (columnSpace_mul ..).symm.trans (by rw [hh]; rfl)
end
end ZilberPink.Coordinates.PeriodSymmetry
