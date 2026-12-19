import ZilberPink.ADEMatch
import ZilberPink.ADENorm

/-!
# Entry bounds in the two rational gradings
-/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open WeightEstimate Matrix Filter
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {α : Type*}
    {E F : GradedEnd w a} {l : Filter α} {t s : α → ℂ} {e : α → RationalChange r}

theorem entry_bound {x y C : ℝ} (hy : 0 < y) {A : Mat r}
    (h : ∀ u, F.D.normSq y (A.mulVec u) ≤ C * E.D.normSq x u) (i : E.Idx F) :
    ‖E.entry F i A‖^2 ≤ C * x^(E.D.grade i.2) * y^(-F.D.grade i.1) := by
  have he := (F.D.coord_bound hy.le i.1 (A.mulVec (E.D.B i.2))).trans (h _)
  rw [E.D.normSq_basis] at he
  rw [_root_.zpow_neg,← div_eq_mul_inv,le_div_iff₀ (zpow_pos hy _),mul_comm]
  exact he

theorem Match.entry_bounds (h : E.Match F l t s e) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ b in l,
    (∀ i, ‖E.entry F i (e b).l‖^2 ≤ C * y (t b)^(E.D.grade i.2) * y (s b)^(-F.D.grade i.1)) ∧
    (∀ j, ‖F.entry E j (e b).v‖^2 ≤ C * y (s b)^(F.D.grade j.2) * y (t b)^(-E.D.grade j.1)) := by
  obtain ⟨C,hC,hb⟩ := h.bounds
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,(y_large h.left).eventually (eventually_gt_atTop 0),
    (y_large h.right).eventually (eventually_gt_atTop 0)] with b hb hx hy
  exact ⟨entry_bound hy (fun u => (hb u).1),entry_bound hx (fun u => (hb u).2)⟩

theorem Match.return_bounds (h : E.Match F l t s e) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ b in l,
    ∀ i, ‖E.entry E i (F.R (e b))‖^2 ≤ C * y (t b)^(-E.degree E i) * y (s b)^(-2:ℤ) := by
  obtain ⟨C,hC,hb⟩ := h.bounds
  let M := C * Fintype.card F.D.Index * C
  refine ⟨M,by unfold M; positivity,?_⟩
  filter_upwards [hb,(y_large h.left).eventually (eventually_gt_atTop 0),
    (y_large h.right).eventually (eventually_gt_atTop 0)] with b hb hx hy i
  let x := y (t b)
  let z := y (s b)
  have hn (u : Vec r) : F.D.normSq z (F.N.mulVec u) ≤
      (Fintype.card F.D.Index * z^(-2:ℤ)) * F.D.normSq z u := by
    rw [_root_.zpow_neg,zpow_ofNat,mul_right_comm,← div_eq_mul_inv,le_div_iff₀ (pow_pos hy 2),mul_comm]
    exact F.D.normSq_N hy u
  have hu (u : Vec r) : E.D.normSq x ((F.R (e b)).mulVec u) ≤ (M * z^(-2:ℤ)) * E.D.normSq x u := by
    rw [R,← mulVec_mulVec,← mulVec_mulVec]
    refine ((hb _).2.trans (mul_le_mul_of_nonneg_left (hn _) hC.le)).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hb u).1 (by positivity)).trans_eq ?_
    unfold M
    ring
  refine (entry_bound hx hu i).trans_eq ?_
  rw [degree,neg_sub,sub_eq_add_neg,zpow_add₀ hx.ne']
  ring

end ZilberPink.Coordinates.SplitLimit.GradedEnd
