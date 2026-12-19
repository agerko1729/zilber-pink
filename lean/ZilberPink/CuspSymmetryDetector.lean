import ZilberPink.CuspSymmetryCode
import ZilberPink.TwistPolarization
import ZilberPink.CompactOrbits

/-!
# One matrix and a fixed pairing bound detect all integral isometries
-/

namespace ZilberPink.Coordinates.CuspSymmetry

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix Tensor Twist PeriodSymmetry JointCusp ComplexGerms
open scoped Matrix.Norms.Elementwise
variable {k d r c : ℕ} {w : ℤ} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {B D : Mat r} {e : RationalChange r}

def Detects (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (D : Mat r) (K : ℕ) :=
  ∀ (e : RationalChange r), e.integral → e ∈ isometries Q →
    let u := mark w (e.l * D)
    WeightDescent.Integral u ∧ (pairing (liftRep 2 1 w Q) u u).re ≤ K ∧
      ∀ B, Polarized w a Q B → (u ∈ step (tag 2 1 w a) (rep 2 1 w B) 0 ↔ Fixes a B e)

theorem exists_code (w : ℤ) (a : Fin r → ℤ) (hd : Q.det ≠ 0) :
    ∃ (D : Mat r) (K : ℕ), IsUnit D ∧ Detects w a Q D K := by
  obtain ⟨D,K,hD,h⟩ := exists_commutation_code hd
  refine ⟨D,K,hD,fun e hi he => ?_⟩
  obtain ⟨hu,hb,hc⟩ := h (fun _ => e.l) (fun _ => hi.1) (fun _ => he)
  have hs := supported_mark w (e.l * D)
  have hi' : WeightDescent.Integral (mark w (e.l * D)) := fun j => hu (idx r 2 1 w j)
  refine ⟨hi',?_,fun B hB => ?_⟩
  · rw [mark,pairing_proj _ hs]
    exact hb
  have hp := Twist.polarized 2 1 hB (map_liftRep 2 1 w (algebraMap ℚ ℂ) Q)
  have hh := hp.piece_iff_steps 0 (mark w (e.l * D))
  rw [hi'.real,sub_zero,and_self] at hh
  rw [← hh,mark,← balanced_iff_piece hB.basis hs,hc w a B hB,fixes_iff hB he]
  exact ⟨fun h T ht => h T ht (fun _ => none),fun h T ht _ => h T ht⟩

end
end ZilberPink.Coordinates.CuspSymmetry
