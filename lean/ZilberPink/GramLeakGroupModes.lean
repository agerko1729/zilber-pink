import ZilberPink.GramLeakBlocks
import ZilberPink.GramLeakScalar

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover FrameTaylor Matrix
variable {P : Finset ℂ} {n : ℕ} {M : Model P n}
    {G : Type} [Group G] [Fintype G] {D : ArithmeticFrame.Deck M G} {h : M.IsArithmetic}
    (A : ArithmeticFrame.Frame D h) {I : Type} [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
    (x y : M.Ω) (d l : ℕ)

open ArithmeticFrame (permute along)
open OrbitDescent.Jet (coeff)

/-- The group-algebra arrays depend on the frame and its Taylor
coefficients, independently of any permutation register. -/
def groupSeries (b : Bool) : Matrix (Fin d) (Fin d) (MonoidAlgebra ℂ G) :=
  fun i j => if j ≤ i then ∑ g, coeff (along M x (A.coefficient (b,g))) (i.val-j.val) • MonoidAlgebra.of ℂ G g else 0

theorem operator_series (b : Bool) :
    operator ρ (groupSeries A x d b) = series (A.jet ρ x b) d := by
  ext ⟨a,i⟩ ⟨c,j⟩
  simp only [operator,groupSeries,series]
  split
  · rw [A.jet_sum,map_sum,Matrix.sum_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul,Matrix.smul_apply,smul_eq_mul,mul_comm]
    simp [permute]
  · simp

def groupShift (G : Type) [Group G] (p q : ℂ) (d l : ℕ) : Matrix (Fin l) (Fin d) (MonoidAlgebra ℂ G) :=
  fun i j => translation p q d l i j • 1

omit [Fintype G] in
theorem operator_shift (p q : ℂ) : operator ρ (groupShift G p q d l) = shift I p q d l := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [operator,groupShift,shift,translation,Matrix.one_apply]

def groupTransport : Matrix (Fin d) (Fin d) (MonoidAlgebra ℂ G) :=
  groupShift G (M.π y).val (M.π x).val l d * groupSeries A y l true *
  groupShift G (M.π x).val (M.π y).val d l * groupSeries A x d false

theorem operator_transport :
    operator ρ (groupTransport A x y d l) = A.cauchyTransport ρ x y d l := by
  simp only [groupTransport,operator_mul,operator_series,operator_shift]
  rfl

end
end ZilberPink.GramLeak
