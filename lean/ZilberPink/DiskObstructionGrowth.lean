import ZilberPink.DiskObstructionCoefficients
import ZilberPink.DiskObstructionProducts

/-!
# Exponential growth between two polydisks
-/

namespace ZilberPink.Precision.DiskObstruction

open Polynomial
noncomputable section

open Coordinates Separation

theorem grow_disk {p : Polynomial ℂ} {A B R : ℝ} {t z : ℂ} {d : ℕ}
    (hd : p.natDegree ≤ d) (hr : 0 < R) (hb : 1 ≤ B)
    (h : ∀ x : ℂ, ‖x-t‖ ≤ R → ‖p.eval x‖ ≤ A) (hz : ‖z-t‖ ≤ B*R) :
    ‖p.eval z‖ ≤ (2*B)^d*A := by
  let q := p.comp (linear t R)
  let x := (z-t)/(R:ℂ)
  have he : q.eval x = p.eval z := by
    dsimp only [q]
    rw [eval_comp,linear_eval]
    have hR : (R:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    unfold x
    congr 1
    field_simp
    ring
  have hc (i : ℕ) : ‖q.coeff i‖ ≤ A := by
    refine coeff_circle (fun w hw => ?_) i
    dsimp only [q]
    rw [eval_comp,linear_eval]
    apply h
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hw
  rw [← he]
  refine eval_upper hb hc ?_ (natDegree_comp_le.trans ((mul_le_of_le_one_right (Nat.zero_le _) (linear_degree _ _)).trans hd))
  dsimp only [x]
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  exact (div_le_iff₀ hr).mpr hz

theorem grow_box {n : ℕ} (p : JetRing n) (t : Vec n) {R B : ℝ} (hr : 0 < R) (hb : 1 ≤ B)
    {d : ℕ} (hd : p.totalDegree ≤ d) {A : ℝ} (h : ∀ x ∈ box t R, ‖MvPolynomial.eval x p‖ ≤ A)
    (x : Vec n) (hx : x ∈ box t (B*R)) :
    ‖MvPolynomial.eval x p‖ ≤ (2*B)^(n*d)*A := by
  induction n generalizing A with
  | zero => simpa using h x (fun i => Fin.elim0 i)
  | succ n ih =>
    have hh (z : ℂ) (hz : ‖z - t 0‖ ≤ R) :
        ‖(specializeHead p (Fin.tail x)).eval z‖ ≤ (2*B)^(n*d)*A := by
      rw [specializeHead,← MvPolynomial.eval_eq_eval_mv_eval',← head_eval]
      refine ih (fixHead p z) (Fin.tail t) ((head_degree p z).trans hd) ?_ (Fin.tail x) (fun i => hx i.succ)
      intro v hv
      rw [head_eval]
      exact h _ (box_cons hz hv)
    have he := grow_disk ((specialize_degree p _).trans hd) hr hb hh (hx 0)
    rw [specializeHead,← MvPolynomial.eval_eq_eval_mv_eval',Fin.cons_self_tail,← mul_assoc,← pow_add] at he
    simpa [Nat.succ_mul,add_comm] using he

theorem compare_size {n : ℕ} {R B S : ℝ} {s t : Vec n} (hr : 0 < R) (hs : 0 ≤ S) (hb : 1 ≤ B)
    (ht : ∀ i, S+‖s i-t i‖ ≤ B*R) (p : JetRing n) {d : ℕ} (hd : p.totalDegree ≤ d) :
    size p s S ≤ (2*B)^(n*d)*size p t R := by
  apply size_le hs
  intro x hx
  apply grow_box p t hr hb hd (fun y hy => le_size p hr.le hy)
  intro i
  rw [show x i-t i = x i-s i + (s i-t i) by ring]
  exact (norm_add_le _ _).trans ((add_le_add_left (hx i) _).trans (ht i))

theorem rough {n : ℕ} {H : ℝ} (hH : 2 ≤ H) {t : Vec n} (ht : ∀ i, ‖t i‖ ≤ Real.exp H)
    {p : ZPoly n} (hp : p ≠ 0) : Real.exp (-(4*n*p.totalDegree*H)) ≤ size (cast n p) t (Real.exp (-H)) := by
  have h : 2 ≤ Real.exp H := by linarith [Real.add_one_le_exp H]
  have ht' (i : Fin n) : 1 + ‖(0:Vec n) i - t i‖ ≤ Real.exp (3*H) * Real.exp (-H) := by
    rw [Pi.zero_apply,zero_sub,norm_neg,← Real.exp_add,show 3*H + -H = H+H by ring,Real.exp_add]
    nlinarith [ht i]
  have hh := compare_size (Real.exp_pos _) zero_le_one (Real.one_le_exp_iff.mpr (by linarith)) ht'
    (cast n p) (cast_degree p).le
  have he : (2*Real.exp (3*H))^(n*p.totalDegree) ≤ Real.exp (4*n*p.totalDegree*H) := calc
    _ ≤ (Real.exp H * Real.exp (3*H))^(n*p.totalDegree) := by gcongr
    _ = _ := by rw [← Real.exp_add,← Real.exp_nat_mul,Nat.cast_mul]; congr 1; ring
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _),mul_comm]
  exact (one_le_size hp).trans (hh.trans (mul_le_mul_of_nonneg_right he (size_nonneg _ _ (Real.exp_pos _).le)))

end
end ZilberPink.Precision.DiskObstruction
