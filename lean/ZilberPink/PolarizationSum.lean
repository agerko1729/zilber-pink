import ZilberPink.TransportForm
import ZilberPink.WeilTransport

/-!
# Changing and adding polarizations

The real structure recovers the splitting from the filtration.
A nonempty finite sum of rational polarizations for a fixed
splitting is again a polarization. Positive definiteness of
the sum of the Weil forms gives nondegeneracy.
-/

namespace ZilberPink.Coordinates

open scoped ComplexOrder

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B C : Mat r} {Q P : Matrix (Fin r) (Fin r) ℚ}

theorem Polarized.piece_iff_steps (hB : Polarized w a Q B) (p : ℤ) (v : Vec r) :
    v ∈ piece a B p ↔ v ∈ step a B p ∧ star v ∈ step a B (w - p) := by
  refine ⟨fun h => ⟨piece_le_step le_rfl h, piece_le_step le_rfl (hB.realForm _ _ h)⟩, ?_⟩
  rintro ⟨hv, hs⟩
  have hu := isUnit_iff_ne_zero.mpr hB.basis
  have hp := SplitAnalytic.projector_kills a B hB (p + 1)
    (show star v ∈ step a B (w + 1 - (p + 1)) by rwa [add_sub_add_right_eq_sub])
  rw [star_star, SplitAnalytic.projector, SplitAnalytic.op, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec] at hp
  have he := congrArg (B⁻¹).mulVec hp
  rw [Matrix.mulVec_mulVec, B.nonsing_inv_mul hu, Matrix.one_mulVec, Matrix.mulVec_zero] at he
  refine ⟨(B⁻¹).mulVec v, ?_, by rw [Matrix.mulVec_mulVec, B.mul_nonsing_inv hu, Matrix.one_mulVec]⟩
  intro j hj
  change a j ≠ p at hj
  by_cases h : ¬ p ≤ a j
  · exact (mem_step_iff a B hu p v).mp hv j h
  have hh : p + 1 ≤ a j := by omega
  simpa only [Matrix.mulVec_diagonal, SplitAnalytic.above, if_pos hh, one_mul, Pi.zero_apply]
    using congrFun he j

theorem Polarized.piece_eq_of_step_eq (hB : Polarized w a Q B) (hC : Polarized w a P C)
    (he : ∀ p, step a B p = step a C p) (p : ℤ) : piece a B p = piece a C p := by
  ext v
  rw [hB.piece_iff_steps, hC.piece_iff_steps, he, he]

theorem Polarized.of_mem_polarizedFrames (hB : Polarized w a Q B) (h : B ∈ polarizedFrames w a P) :
    Polarized w a P B := by
  obtain ⟨_, C, hc, he⟩ := h
  exact hc.of_piece_eq hB.basis (hB.piece_eq_of_step_eq hc he)

variable {ι : Type*} (s : Finset ι) (F : ι → Matrix (Fin r) (Fin r) ℚ)

theorem pairing_sum (v u : Vec r) :
    pairing (∑ i ∈ s, F i) v u = ∑ i ∈ s, pairing (F i) v u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairing]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    simp only [pairing, Matrix.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib]

theorem Polarized.sum (hs : s.Nonempty) (h : ∀ i ∈ s, Polarized w a (F i) B) :
    Polarized w a (∑ i ∈ s, F i) B := by
  obtain ⟨i, hi⟩ := hs
  let M := ∑ j ∈ s, F j
  have he : M.map (algebraMap ℚ ℂ) = ∑ j ∈ s, (F j).map (algebraMap ℚ ℂ) := by
    ext k l
    simp only [M, Matrix.map_apply, Matrix.sum_apply, map_sum]
  have hp : (weilForm w a M B).PosDef := by
    rw [weilForm, he, Matrix.transpose_sum, Finset.sum_mul]
    exact Matrix.posDef_sum ⟨i, hi⟩ fun j hj => weil_posDef (h j hj)
  refine ⟨(h i hi).basis, ?_, ?_, (h i hi).realForm, ?_, ?_⟩
  · intro hz
    have hd := ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit).ne_zero
    have hl := (algebraMap ℚ ℂ).map_det M
    change (algebraMap ℚ ℂ) M.det = (M.map (algebraMap ℚ ℂ)).det at hl
    change M.det = 0 at hz
    rw [weilForm, Matrix.det_mul, Matrix.det_transpose, ← hl, hz, map_zero, zero_mul] at hd
    exact hd rfl
  · intro k l
    rw [Matrix.sum_apply, Matrix.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => (h j hj).parity k l
  · intro p q v u hv hu hn
    rw [pairing_sum]
    exact Finset.sum_eq_zero fun j hj => (h j hj).orthogonal p q v u hv hu hn
  · intro p v hv hn
    rw [pairing_sum, Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_pos (fun j hj => (h j hj).positive p v hv hn) ⟨i, hi⟩

end ZilberPink.Coordinates
