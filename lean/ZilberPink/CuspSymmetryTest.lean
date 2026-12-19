import ZilberPink.CuspSymmetryUntwist

/-!
# Analytic tests on tuples of distinct stabilizers after removing the logarithms
-/

namespace ZilberPink.Coordinates.CuspSymmetry

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix Tensor Twist PeriodSymmetry JointCusp ComplexGerms
open scoped Matrix.Norms.Elementwise
variable {k d r c : ℕ} {w : ℤ} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {B D : Mat r} {e : RationalChange r}

def Good (a : Fin r → ℤ) (H : Vec k × Vec d → Mat r) (N : Fin k → Mat r)
    (Γ : Subgroup (RationalChange r)) (test : (Vec k × Vec d) → (Fin c → Mat r) → Prop)
    (x : Vec k × Vec d) (z : Vec k) : Prop :=
  ∃ E : Fin c → RationalChange r, Injective E ∧
    (∀ i, E i ∈ Γ ∧ Fixes a (H (z,x.2)) (E i)) ∧ test x (untwist N E z)

def AnalyticTest (test : (Vec k × Vec d) → (Fin c → Mat r) → Prop) : Prop :=
  ∀ B, (∀ i, (B i).det ≠ 0) →
    ZerosAt {s : (Vec k × Vec d) × (Fin c → Mat r) | test s.1 s.2} (0,B)

variable {N : Fin k → Mat r} (hn : Logs N) (E : Fin c → RationalChange r)
include hn

theorem untwist_det (z : Vec k) (i) : (untwist N E z i).det ≠ 0 := by
  simp only [untwist,det_mul]
  exact mul_ne_zero (mul_ne_zero (action_det hn.commute _) (E i).det_left_ne_zero) (action_det hn.commute _)

theorem analytic_untwist (z : Vec k) : AnalyticAt ℂ (untwist N E) z := by
  apply analyticAt_pi_iff.mpr
  intro i
  have h := analytic_action hn.commute hn.nilp
  exact HodgeMinors.Relative.analytic_mul
    (HodgeMinors.Relative.analytic_mul ((h (-z)).comp_of_eq analyticAt_id.neg rfl) analyticAt_const) (h z)

theorem AnalyticTest.untwisted {test : (Vec k × Vec d) → (Fin c → Mat r) → Prop}
    (h : AnalyticTest test) (z : Vec k) :
    ZerosAt {s : (Vec k × Vec d) × Vec k | test s.1 (untwist N E s.2)} (0,z) :=
  (h _ (untwist_det hn E z)).preimage
    (analyticAt_fst.prod ((analytic_untwist hn E z).comp_of_eq analyticAt_snd rfl)) rfl

end
end ZilberPink.Coordinates.CuspSymmetry
