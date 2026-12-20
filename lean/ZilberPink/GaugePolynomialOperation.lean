import ZilberPink.GaugePolynomialBasic

/-!
# Coefficient identities for a comparison of bilinear operations
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

variable {P : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} {A B C : Data r} {F G : ℂ → Mat r}

open PlaneFlag
variable {Q R : PolMat r} {b d : ℕ} {z : ℂ}

def OperationEq (A B : Data r) (z : ℂ) (M : Mat r) :=
  ∀ i, M * A (some i) z = ∑ j, M j i • (B (some j) z * M)

theorem bracket_single (i : Fin r) (v : Vec r) :
    bracket A z (Pi.single i 1) v = (A (some i) z).mulVec v := by
  simp [bracket,Pi.single_apply]

theorem operation_iff (M : Mat r) :
    OperationEq A B z M ↔ ∀ u v, M.mulVec (bracket A z u v) = bracket B z (M.mulVec u) (M.mulVec v) := by
  constructor
  · intro h u v
    unfold OperationEq at h
    unfold bracket
    rw [Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,h,Matrix.sum_mulVec,Matrix.smul_mulVec,
      Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_smul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  intro h i
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  have he := h (Pi.single i 1) v
  rw [bracket_single,Matrix.mulVec_single_one] at he
  simpa only [bracket,Matrix.mulVec_mulVec,Matrix.col_apply,Matrix.sum_mulVec,Matrix.smul_mulVec] using he

def opRight (N : Numerators r) (Q : PolMat r) (i : Fin r) :=
  ∑ j, Q j i • (N (some j) * Q)

theorem op_degree {N : Numerators r} (hn : BoundedBy N d) (hQ : DegreeLE Q b) (i : Fin r) :
    DegreeLE (opRight N Q i) (d+2*b) := by
  apply DegreeLE.sum
  intro j
  exact (((hn (some j)).mul hQ).smul (hQ j i)).mono (by omega)

theorem op_eval {N : Numerators r} (hn : Numerator P B N) (i : Fin r) (hz : z ∉ P) :
    evaluate (opRight N Q i) z = poles P z • ∑ j, evaluate Q z j i • (B (some j) z * evaluate Q z) := by
  rw [opRight,evaluate_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [evaluate_smul,evaluate_mul,hn _ z hz,smul_mul_assoc,smul_comm]
  rfl

end FilteredLine
end
end ZilberPink.Fuchsian
