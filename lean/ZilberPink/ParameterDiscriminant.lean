import ZilberPink.ParameterSylvester

/-!
# A polynomial bound on the discriminant of a plane equation
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

namespace CoeffBound
variable {L : CoeffField} {N H d : ℕ} {p : Poly}

theorem modified (h : ∀ i, CoeffBound L N H d (p.coeff i))
    (i j : Fin (p.natDegree-1+p.natDegree)) :
    CoeffBound L N (H+p.natDegree+(d+1)) d (p.sylvesterDeriv i j) := by
  by_cases hn : p.natDegree = 0
  · have := i.isLt
    omega
  rw [Polynomial.sylvesterDeriv,dif_neg hn,Matrix.updateRow_apply]
  split
  · split
    · simpa using (nat (N := N) (L := L) (d := d) 1).mono (show 1 ≤ H+p.natDegree+(d+1) by omega) le_rfl
    split
    · exact (nat (N := N) (L := L) (d := d) p.natDegree).mono (by omega) le_rfl
    exact zero
  exact sylvester (derivative h) (fun k => (h k).mono (by omega) le_rfl) _ _ i j

theorem discriminant (h : ∀ i, CoeffBound L N H d (p.coeff i)) :
    let s := p.natDegree-1+p.natDegree
    CoeffBound L (N^s) (detCost s d (H+p.natDegree+(d+1))) (s*d) p.discr := by
  rw [Polynomial.discr,mul_comm p.sylvesterDeriv.det]
  exact (det p.sylvesterDeriv (modified h)).signed _

end CoeffBound

end Equation
end
end ZilberPink.Energy.Characters
