import ZilberPink.AAQHomogenize
import ZilberPink.ZLBase

/-!
# Transferring a lower bound between standard charts
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

theorem eval_chart_change {p : JetRing n} {d : ℕ} (hd : p.IsHomogeneous d)
    {x : X} {i j : Fin n} (hj : M.rep x j ≠ 0) :
    eval (M.chart i x) p = M.chart i x j ^ d * eval (M.chart j x) p := by
  have he : M.chart i x = M.chart i x j • M.chart j x := by
    funext k
    change M.rep x k / M.rep x i = M.rep x j / M.rep x i * (M.rep x k / M.rep x j)
    rw [div_mul_div_comm,mul_comm (M.rep x j),mul_div_mul_right _ _ hj]
  exact (congrArg (fun v => eval v p) he).trans (Chow.eval_smul_of_homogeneous hd _ _)

theorem chartIdeal_homogeneous {p : JetRing n} {d : ℕ} (hd : p.IsHomogeneous d)
    {Y : Subvariety X} {x : X} (hx : x ∈ (Y : Set X)) {i j : Fin n}
    (hi : M.rep x i ≠ 0) (hp : p ∈ M.chartIdeal i (Y : Set X)) :
    p ∈ M.chartIdeal j (Y : Set X) := by
  apply (M.mem_chartIdeal _ _ _).mpr
  apply M.subset_closed_of_near (M.isClosed_chart_equation j p) hx
  refine ⟨i,hi,Set.univ,univ_mem,fun y hy _ hY _ => ?_⟩
  rw [M.eval_chart_change hd hy,(M.mem_chartIdeal _ _ _).mp hp y hY hy,mul_zero]

def SeparatedTests (Y : Subvariety X) (k : ℕ) (A : ℝ) (x : X) : Prop :=
  x ∈ (Y : Set X) ∧ ∀ j, M.rep x j ≠ 0 → ∀ p ∈ tests (Fin n) k,
    p ∉ M.chartIdeal j (Y : Set X) → Real.exp (-A) ≤ ‖eval (M.chart j x) p‖

theorem separatedTests_of_chart {Y : Subvariety X} {x : X} (hx : x ∈ (Y : Set X)) {i : Fin n}
    (hi : M.rep x i ≠ 0) {A : ℝ} (hA : 0 ≤ A) {k : ℕ}
    (hu : ∀ j, ‖M.chart i x j‖ ≤ Real.exp A)
    (hl : ∀ p ∈ tests (Fin n) ((k+1)^2), p ∉ M.chartIdeal i (Y : Set X) →
      Real.exp (-A) ≤ ‖eval (M.chart i x) p‖) :
    M.SeparatedTests Y k (((k : ℝ)+1)*A) x := by
  refine ⟨hx,fun j hj p hp hn => ?_⟩
  obtain ⟨q,hq,d,hd,hhom,he⟩ := exists_homogeneous_test j hp
  have ht : q ∉ M.chartIdeal i (Y : Set X) := by
    intro h
    apply hn
    apply (M.mem_chartIdeal _ _ _).mpr
    intro v hv hvj
    rw [← he (M.chart j v) (div_self hvj)]
    exact (M.mem_chartIdeal _ _ _).mp (M.chartIdeal_homogeneous hhom hx hi h) v hv hvj
  have h := hl q hq ht
  rw [M.eval_chart_change hhom hj,he (M.chart j x) (div_self hj),norm_mul,norm_pow] at h
  have hb : ‖M.chart i x j‖ ^ d ≤ Real.exp ((k : ℝ)*A) := by
    rw [Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hu j) d).trans
      (pow_le_pow_right₀ (Real.one_le_exp hA) hd)
  rw [show -(((k : ℝ)+1)*A) = -A - (k : ℝ)*A by ring,Real.exp_sub,div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

end
end ZilberPink.Coordinates.ProjectiveModel
