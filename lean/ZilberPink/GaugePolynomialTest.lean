import ZilberPink.GaugePolynomialBasic

/-!
# Polynomial equations on the coefficients of forward and inverse gauges
-/

/-!
## Coefficient identities for a comparison of bilinear operations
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

/-! ## Testing the gauge identities -/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

variable {P : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} {A B C : Data r} {F G : ℂ → Mat r}

open PlaneFlag
variable {Q R : PolMat r} {b d : ℕ} {z : ℂ}

variable {M N : Numerators r}

/-- All entries in these identities are polynomials. The connection
equations are cleared by the common puncture polynomial. -/
def Identities (P : Finset ℂ) (a : Fin r → ℤ) (M N : Numerators r) (Q R : PolMat r) :=
  R * Q = 1 ∧ (∀ i j, a i < a j → Q i j = 0) ∧
  polePolynomial P • derivative Q = N none * Q - Q * M none ∧
  ∀ i, Q * M (some i) = opRight N Q i

def PolyTest (P : Finset ℂ) (a : Fin r → ℤ) (M N : Numerators r) (b : ℕ) :=
  ∃ Q R : PolMat r, DegreeLE Q b ∧ DegreeLE R b ∧ Identities P a M N Q R ∧ Identities P a N M R Q

theorem eval_one (z : ℂ) : evaluate (1 : PolMat r) z = 1 := map_one (Polynomial.evalRingHom z).mapMatrix

theorem differential_eval (hm : Numerator P A M) (hn : Numerator P B N) (hz : z ∉ P) :
    evaluate (polePolynomial P • derivative Q) z = evaluate (N none * Q - Q * M none) z ↔
    DiskFlow.Between (A none) (B none) (evaluate Q) z := by
  rw [evaluate_smul,eval_polePolynomial,evaluate_sub,evaluate_mul,evaluate_mul,hm _ z hz,hn _ z hz,
    smul_mul_assoc,mul_smul_comm,← smul_sub]
  constructor
  · intro h
    exact (hasDerivAt_evaluate Q z).congr_deriv (smul_right_injective _ ((poles_ne_zero P z).mpr hz) h)
  intro h
  exact congrArg (poles P z • ·) ((hasDerivAt_evaluate Q z).unique h)

theorem operation_eval (hm : Numerator P A M) (hn : Numerator P B N) (hz : z ∉ P) :
    (∀ i, evaluate (Q * M (some i)) z = evaluate (opRight N Q i) z) ↔ OperationEq A B z (evaluate Q z) := by
  unfold OperationEq
  refine forall_congr' fun i => ?_
  rw [evaluate_mul,hm _ z hz,mul_smul_comm,op_eval hn _ hz]
  exact ⟨fun h => smul_right_injective _ ((poles_ne_zero P z).mpr hz) h,congrArg (poles P z • ·)⟩

theorem Identities.arrow (h : Identities P a M N Q R) (hm : Numerator P A M) (hn : Numerator P B N) :
    Arrow P a A B (evaluate Q) := by
  refine ⟨regular_polynomial _,fun z hz => (differential_eval hm hn hz).mp (by rw [h.2.2.1]),
    fun z _ i j hij => ?_,fun z hz => (operation_iff _).mp ((operation_eval hm hn hz).mp ?_)⟩
  · change (Q i j).eval z = 0
    rw [h.2.1 i j hij,Polynomial.eval_zero]
  exact fun i => congrArg (fun L => evaluate L z) (h.2.2.2 i)

theorem PolyTest.iso (h : PolyTest P a M N b) (hm : Numerator P A M) (hn : Numerator P B N) : Iso P a A B := by
  obtain ⟨Q,R,_,_,hf,hg⟩ := h
  refine ⟨_,_,hf.arrow hm hn,hg.arrow hn hm,fun z _ => ?_⟩
  simp only [← evaluate_mul,hf.1,hg.1,eval_one,and_self]

end FilteredLine
end
end ZilberPink.Fuchsian
