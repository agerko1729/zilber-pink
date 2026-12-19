import ZilberPink.AASGap

/-!
# The supremum on a closed complex polydisk
-/

namespace ZilberPink.Precision.DiskObstruction

open Polynomial
noncomputable section

open Coordinates Separation

variable {n : ℕ}

def box (t : Vec n) (R : ℝ) : Set (Vec n) := {x | ∀ i, ‖x i - t i‖ ≤ R}

theorem box_eq_closedBall {R : ℝ} (hR : 0 ≤ R) (t : Vec n) : box t R = Metric.closedBall t R := by
  ext x
  rw [Metric.mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg hR]
  rfl

theorem box_cons {t : Vec (n+1)} {R : ℝ} {z : ℂ} {x : Vec n}
    (hz : ‖z-t 0‖ ≤ R) (hx : x ∈ box (Fin.tail t) R) : Fin.cons z x ∈ box t R :=
  Fin.cases hz hx

def size (p : JetRing n) (t : Vec n) (R : ℝ) : ℝ := sSup ((fun x => ‖MvPolynomial.eval x p‖) '' box t R)

theorem greatest (p : JetRing n) (t : Vec n) {R : ℝ} (hR : 0 ≤ R) :
    IsGreatest ((fun x => ‖MvPolynomial.eval x p‖) '' box t R) (size p t R) := by
  unfold size
  rw [box_eq_closedBall hR]
  apply (isCompact_closedBall _ _).image (MvPolynomial.continuous_eval p).norm |>.isGreatest_sSup
  exact ⟨_,t,Metric.mem_closedBall_self hR,rfl⟩

theorem size_attains (p : JetRing n) (t : Vec n) {R : ℝ} (hR : 0 ≤ R) :
    ∃ x ∈ box t R, ‖MvPolynomial.eval x p‖ = size p t R := (greatest p t hR).1

theorem le_size (p : JetRing n) {t : Vec n} {R : ℝ} (hR : 0 ≤ R) {x : Vec n} (hx : x ∈ box t R) :
    ‖MvPolynomial.eval x p‖ ≤ size p t R := (greatest p t hR).2 ⟨x,hx,rfl⟩

theorem size_nonneg (p : JetRing n) (t : Vec n) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ size p t R := by
  obtain ⟨x,_,hx⟩ := size_attains p t hR
  exact hx ▸ norm_nonneg _

theorem size_le {p : JetRing n} {t : Vec n} {R A : ℝ} (hR : 0 ≤ R)
    (h : ∀ x ∈ box t R, ‖MvPolynomial.eval x p‖ ≤ A) : size p t R ≤ A := by
  obtain ⟨x,hx,he⟩ := size_attains p t hR
  exact he ▸ h x hx

def fixHead (p : JetRing (n+1)) (t : ℂ) : JetRing n :=
  (MvPolynomial.finSuccEquiv ℂ n p).eval (MvPolynomial.C t)

theorem head_eval (p : JetRing (n+1)) (z : ℂ) (x : Vec n) :
    MvPolynomial.eval x (fixHead p z) = MvPolynomial.eval (Fin.cons z x) p := by
  rw [fixHead,MvPolynomial.eval_eq_eval_mv_eval',eval_map,← eval₂_at_apply,MvPolynomial.eval_C]

theorem head_degree (p : JetRing (n+1)) (z : ℂ) : (fixHead p z).totalDegree ≤ p.totalDegree := by
  unfold fixHead
  rw [eval_eq_sum_range]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k _
  rw [← map_pow]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C,add_zero]
  by_cases he : (MvPolynomial.finSuccEquiv ℂ n p).coeff k = 0
  · simp [he]
  exact (Nat.le_add_right ..).trans (MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le _ _ he)

theorem specialize_degree (p : JetRing (n+1)) (x : Vec n) :
    (specializeHead p x).natDegree ≤ p.totalDegree := by
  apply natDegree_map_le.trans
  rw [MvPolynomial.natDegree_finSuccEquiv]
  exact MvPolynomial.degreeOf_le_totalDegree _ _

end
end ZilberPink.Precision.DiskObstruction
