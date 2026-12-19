import ZilberPink.BranchProbe
import ZilberPink.BranchSymmetric

/-! # Equations for Jacobian order in terms of untwisted flags and stabilizers -/

namespace ZilberPink.Coordinates.JointCusp.BranchProbe

open HodgeMinors Filter Set
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {k d c r : ℕ} (m : Fin k → ℕ)

variable {N : Fin k → Mat r} {F : Space k d → Mat r} (a : Fin r → ℤ)

def frame (N : Fin k → Mat r) (F : Space k d → Mat r) (x : Space k d) (t : Parameters k d) :=
  action N (split k d t).1 * F (move x t)

theorem frame_zero (x : Space k d) : frame N F x 0 = F x := by simp [frame,move_zero]

theorem analytic_frame {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {t : E}
    (hn : Logs N) {u : E → Space k d} {v : E → Parameters k d}
    (hu : AnalyticAt ℂ u t) (hv : AnalyticAt ℂ v t) (hv₀ : v t = 0) (hf : AnalyticAt ℂ F (u t)) :
    AnalyticAt ℂ (fun z => frame N F (u z) (v z)) t := by
  have hh : move (u t) (v t) = u t := by rw [hv₀,move_zero]
  exact Relative.analytic_mul ((analytic_action hn.commute hn.nilp _).comp
    (analyticAt_fst.comp (((split k d).analyticAt _).comp hv))) (hf.comp_of_eq (analytic_move hu hv) hh)

def values (N : Fin k → Mat r) (F : Space k d → Mat r) (x : Space k d) (B : Fin c → Mat r)
    (t : Parameters k d) := BranchFrame.moments (fun i => BranchFrame.normalize a (F x) (B i) (frame N F x t))

def test (N : Fin k → Mat r) (F : Space k d → Mat r) (p j : ℕ) (x : Space k d) (B : Fin c → Mat r) : Prop :=
  ComplexGerms.LocalBranch.Thick p j (values a N F x B) 0

theorem zerosAt_test (hn : Logs N) (hf : AnalyticAt ℂ F 0) (hd : (F 0).det ≠ 0) (p j : ℕ)
    (B : Fin c → Mat r) (hB : ∀ i, (B i).det ≠ 0) :
    ComplexGerms.ZerosAt {t : Space k d × (Fin c → Mat r) | test a N F p j t.1 t.2} (0,B) := by
  let E := (Space k d × (Fin c → Mat r)) × Parameters k d
  let x : E := ((0,B),0)
  have hu : AnalyticAt ℂ (fun t : E => t.1.1) x := analyticAt_fst.comp analyticAt_fst
  have hv : AnalyticAt ℂ (fun t : E => t.1.2) x := analyticAt_snd.comp analyticAt_fst
  have hw : AnalyticAt ℂ (fun t : E => frame N F t.1.1 t.2) x := analytic_frame hn hu analyticAt_snd rfl hf
  have hh : AnalyticAt ℂ (fun t : E => values a N F t.1.1 t.1.2 t.2) x :=
    BranchFrame.analytic_moments fun i => BranchFrame.analytic_normalize a (hf.comp_of_eq hu rfl)
      (analyticAt_pi_iff.mp hv i) hw hd (hB i) (frame_zero _)
  exact ComplexGerms.LocalBranch.thick_zerosAt hh p j

end
end ZilberPink.Coordinates.JointCusp.BranchProbe
