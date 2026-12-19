import ZilberPink.CurveSemidirectTopology
import ZilberPink.AOStabilizer

/-!
# Comparison of arithmetic and conjugation orbits
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace CurveAction

open Arithmetic SemidirectProduct

variable {F G : Type} [Group F] [Group G] (α : G →* MulAut F)

theorem conjugate_left (a : Total α) (b : kernel α) :
    leftEquiv α (conj (kernel α) a b) = a.left * α a.right (leftEquiv α b) * a.left⁻¹ := by
  change (a * b.val * a⁻¹).left = _
  simp only [mul_left,mul_right,inv_left,show b.val.right = 1 from b.property,mul_one,map_inv]
  change a.left * α a.right b.val.left * (α a.right ((α a.right).symm a.left))⁻¹ = _
  rw [MulEquiv.apply_symm_apply]
  rfl

variable {K : Type} [Field K] {r : ℕ} (ρ : F →* Square K r)

abbrev geometricRep : kernel α →* Square K r := ρ.comp (leftEquiv α).toMonoidHom

theorem conjugate_trace (a : Total α) (b : kernel α) :
    matrixTrace (geometricRep α ρ) (conj (kernel α) a b) =
      matrixTrace ρ (α a.right (leftEquiv α b)) := by
  change (ρ (leftEquiv α _)).trace = (ρ _).trace
  rw [conjugate_left,map_mul,map_mul,Matrix.trace_mul_comm,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

theorem finite_conj_iff :
    (traceOrbit (conj (kernel α)) (matrixTrace (geometricRep α ρ))).Finite ↔
      (traceOrbit α (matrixTrace ρ)).Finite := by
  constructor
  · intro h
    refine (h.image fun u => u ∘ (leftEquiv α).symm).subset ?_
    rintro _ ⟨g,rfl⟩
    refine ⟨_,mem_range_self (inr g : Total α),funext fun y => ?_⟩
    exact conjugate_trace α ρ (inr g) ((leftEquiv α).symm y)
  intro h
  refine (h.image fun u => u ∘ leftEquiv α).subset ?_
  rintro _ ⟨a,rfl⟩
  exact ⟨_,mem_range_self a.right,funext fun b => (conjugate_trace α ρ a b).symm⟩

end CurveAction

end
end ZilberPink.Coordinates
