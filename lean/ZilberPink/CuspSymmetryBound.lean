import ZilberPink.CuspSymmetryInverse
import ZilberPink.CuspSymmetryPairing

/-!
# Uniform boundedness of integral Hodge isometries in the original lattice
-/

namespace ZilberPink.Coordinates.CuspSymmetry

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix Module WeightDescent DiskMetric WeightEstimate UniformClass PeriodSymmetry
open scoped Matrix.Norms.Elementwise
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {B : Mat r} {e : RationalChange r} {b : Basis (Fin r) ℂ (Vec r)}
    {f : Fin r → ℝ} {A C : ℝ}

theorem bound (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (hb : ∀ i, Integral (b i)) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∃ L : ℝ, ∀ (B : Mat r) (f : Fin r → ℝ), Polarized w a Q B → (∀ i, 0 < f i) → (∏ i, f i) = 1 →
      (∀ i, ‖(torusOperator w a B Complex.I).mulVec (b i)‖ ≤ A*f i) →
      (∀ i, sq w a Q B (b i) ≤ C*f i) →
      ∀ e ∈ integralFlagTransports a Q Q B B, ‖e.l‖ ≤ L := by
  obtain ⟨L,hL,h⟩ := probe_bound (w := w) (a := a) Q hb hC
  let P := (Q.map (algebraMap ℚ ℂ)).transpose.mulVecLin.toContinuousLinearMap
  obtain ⟨K,hK⟩ := two_inverses (r := r) ((rows b).det * (weilForm w a Q 1).det)
    ((rows b).det * (torusOperator w a 1 Complex.I).det) (‖P‖*A) A L hL
  refine ⟨K,fun B f hB hf hd ha hc e he => hK _ _ _ (det_gram b f hB hd) (nonzero b hB)
    (images_det hB hd) (images_ne hB) (gram_bound hB (fun i => (hb i).real) hf hA ha)
    (images_bound hA hf ha) (h B f hB hf hc e he)⟩

end
end ZilberPink.Coordinates.CuspSymmetry
