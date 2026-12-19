import ZilberPink.StabilizerComponents

/-!
# Flag stabilizers among rational isometries of a single marked fiber
-/

namespace ZilberPink.Coordinates.PeriodSymmetry

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

def isometries (Q : Matrix (Fin r) (Fin r) ℚ) : Subgroup (RationalChange r) where
  carrier := {e | ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u}
  one_mem' := by intro v u; change pairing Q ((1:Mat r).mulVec v) ((1:Mat r).mulVec u) = _; simp
  mul_mem' := by
    intro e f he hf v u
    rw [RationalChange.mul_l,← mulVec_mulVec,← mulVec_mulVec,he,hf]
  inv_mem' := by
    intro e he v u
    rw [RationalChange.inv_l,← he,mulVec_mulVec,mulVec_mulVec,e.lv,one_mulVec,one_mulVec]

def Fixes (a : Fin r → ℤ) (B : Mat r) (e : RationalChange r) :=
  ∀ p, e.l.mulVec '' step a B p = step a B p

theorem fixes_iff {B : Mat r} (hB : Polarized w a Q B) {e : RationalChange r} (he : e ∈ isometries Q) :
    Fixes a B e ↔ ∀ T ∈ pointGroup w a B, Commute T e.l := by
  have h := PolarizedQuotient.mem_flagStabilizer_iff_commute (C := ⟨B,hB.mem_polarizedFrames⟩)
    (Γ := isometries Q) (fun _ h => h) hB (fun _ => rfl) e
  exact ⟨fun hh => (h.mp ⟨he,hh⟩).2,fun hh => (h.mpr ⟨he,hh⟩).2⟩
end
end ZilberPink.Coordinates.PeriodSymmetry
