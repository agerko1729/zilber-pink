import ZilberPink.ADDParameters
import ZilberPink.CompactArcs

/-!
# Equations for a fixed marking of two logarithmic flags

If the marking intertwines their nilpotents up to a scalar
factor, the common logarithmic flow cancels from the
coincidence test. With commensurable parameters the
remaining flag equations are holomorphic at the puncture.
-/

namespace ZilberPink.Coordinates.LogPair

open Filter Matrix HodgeMinors ComplexGerms
open scoped Topology

variable {d : ℕ} {T N N' : Mat d} {c : ℂ}

open scoped Matrix.Norms.Frobenius in
theorem phase_intertwines (h : T * N = c • (N' * T)) (z : ℂ) :
    T * phase N z = phase N' (c*z) * T := by
  have he : SemiconjBy T (z • N) ((c*z) • N') := by
    unfold SemiconjBy
    rw [mul_smul_comm,h,smul_smul,mul_comm z c,smul_mul_assoc]
  exact he.exp_right

open scoped Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {V : Variation M d} {r s : ℝ} {f g : ℂ → X} {x : X} {P P' : RationalChange d}
    (D : V.LogDisk 0 r f x P) (E : V.LogDisk 0 s g x P')
    (e : RationalChange d) {a b : ℕ}

def correspondence (a b : ℕ) : Set (ℂ × ℂ) :=
  {u | ∀ p, step V.label (e.l * D.A (left b u)) p = step V.label (E.frame (right a u) u.2) p}

theorem mem_correspondence_iff (h : e.l * D.N = c • (E.N * e.l)) (u : ℂ × ℂ) (z : ℂ) :
    u ∈ correspondence D E e a b ↔ ∀ p, step V.label (e.l * D.frame (left b u) z) p =
      step V.label (E.frame (right a u) (c*z + u.2)) p := by
  have h₁ : e.l * D.frame (left b u) z = phase E.N (c*z) * (e.l * D.A (left b u)) := by
    rw [Variation.LogDisk.frame,← mul_assoc,phase_intertwines h,mul_assoc]
  have h₂ : E.frame (right a u) (c*z + u.2) = phase E.N (c*z) * E.frame (right a u) u.2 := by
    rw [Variation.LogDisk.frame,phase_add,mul_assoc]
    rfl
  rw [h₁,h₂]
  constructor
  · exact fun h p => step_mul_congr _ (h p)
  intro h p
  simpa only [← mul_assoc,phase_neg_mul,one_mul] using step_mul_congr (phase E.N (-(c*z))) (h p)

theorem zerosAt_correspondence (ha : 0 < a) (hb : 0 < b) (w : ℂ) :
    ZerosAt (correspondence D E e a b) (0,w) := by
  let F := fun u => e.l * D.A (left b u)
  let G := fun u => E.frame (right a u) u.2
  have hx : left b (0,w) = 0 := by simp [left,hb.ne']
  have hy : right a (0,w) = 0 := by simp [right,ha.ne']
  have hF : AnalyticAt ℂ F (0,w) :=
    ((LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ e.l)).analyticAt _).comp
      (D.analytic.comp_of_eq (analytic_left b (0,w)) hx)
  have hG : AnalyticAt ℂ G (0,w) := by
    have h₁ := (phase_analytic E.nilp w).comp_of_eq (analyticAt_snd (p := ((0:ℂ),w))) rfl
    have h₂ := E.analytic.comp_of_eq (analytic_right a (0,w)) hy
    refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
    exact Finset.analyticAt_fun_sum Finset.univ fun k _ =>
      (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h₁ i) k).mul
        (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h₂ k) j)
  have h₁ : (F (0,w)).det ≠ 0 := by
    simp only [F,hx,det_mul]
    exact mul_ne_zero e.det_left_ne_zero D.det
  have h₂ : (G (0,w)).det ≠ 0 := by
    simp only [G,Variation.LogDisk.frame,hy,det_mul]
    exact mul_ne_zero (phase_det E.N w) E.det
  have hc : Continuous (fun A : Mat d => A.det) := by fun_prop
  have he := analyticAt_flagMatch V.label
    (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hF i) j)
    (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hG i) j)
  apply ((ZerosAt.singleton 0 _).preimage he rfl).congr
  filter_upwards [hF.continuousAt.tendsto.eventually (hc.continuousAt.eventually_ne h₁),
    hG.continuousAt.tendsto.eventually (hc.continuousAt.eventually_ne h₂)] with u hF hG
  exact flagMatch_eq_zero V.label hF hG

end ZilberPink.Coordinates.LogPair
