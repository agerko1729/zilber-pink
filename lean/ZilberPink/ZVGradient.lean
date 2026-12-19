import ZilberPink.ZVMotion
import ZilberPink.ZVComplex

/-!
# The gradient bound from infinitesimal dilatation

At a parameter center, any first-order upper bound for
the conjugate-linear to complex-linear ratio gives
twice that bound for the derivative of log energy.
-/

namespace ZilberPink.Energy.Cut

open Function Set Filter Hermitian Dilatation
open scoped Topology

variable {T F Ω Θ : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace Ω] [TopologicalSpace Θ] {a : T} {E : T → ℝ} {M : ℝ}

theorem norm_derivative_of_disk_bounds (hM : 0 ≤ M)
    (h : ∀ R : ℝ, M < R → ∀ᶠ t in 𝓝 a, |E t-E a| ≤ Real.log ((1+R*dist t a)/(1-R*dist t a))) :
    ‖fderiv ℝ E a‖ ≤ 2*M := by
  refine le_of_forall_gt_imp_ge_of_dense fun C hC => ?_
  let R := (2*M+C)/4
  have hR : M < R := by dsimp [R]; linarith
  have hp : 0 < R := hM.trans_lt hR
  have hl : 2*R < C := by dsimp [R]; linarith
  have hc : ContinuousAt (fun t => C*(1-R*dist t a)) a :=
    continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.dist continuousAt_const)))
  refine norm_fderiv_le_of_lip' ℝ (by linarith) ?_
  filter_upwards [h R hR,continuousAt_const.eventually_lt hc
    (show 2*R < C*(1-R*dist a a) by simpa using hl)] with t ht hsmall
  have hd : 0 < 1-R*dist t a := pos_of_mul_pos_right (lt_trans (by positivity) hsmall) (by linarith)
  have hK : 0 < (1+R*dist t a)/(1-R*dist t a) := div_pos (by positivity) hd
  rw [Real.norm_eq_abs,← dist_eq_norm]
  calc
    _ ≤ _ := ht
    _ ≤ (1+R*dist t a)/(1-R*dist t a)-1 := Real.log_le_sub_one_of_pos hK
    _ ≤ C*dist t a := by
      rw [sub_le_iff_le_add,div_le_iff₀ hd]
      nlinarith only [mul_le_mul_of_nonneg_right hsmall.le (dist_nonneg (x := t) (y := a))]

variable [Group F] {X : FlatCover F Ω} {Y : FlatCover F Θ} {r : ℕ} {ρ : F →* Mat r}

def MarkedMap.BeltramiBound (φ : MarkedMap X Y) (t : ℝ) : Prop :=
  ∀ z ∈ X.base, ‖antiCoeff (fderiv ℝ φ.base z)‖ ≤ t*‖linearCoeff (fderiv ℝ φ.base z)‖

theorem MarkedMotion.disk_bound (φ : MarkedMotion X Y) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (h : φ.forward.BeltramiBound t) (hne : (wholeValues X ρ).Nonempty) (hp : 0 < wholeEnergy X ρ) :
    0 < wholeEnergy Y ρ ∧ |Real.log (wholeEnergy Y ρ)-Real.log (wholeEnergy X ρ)| ≤ Real.log ((1+t)/(1-t)) :=
  φ.log_compare (div_pos (by linarith) (sub_pos.mpr ht')) (fun z hz => beltrami _ ht ht' (h z hz)) hne hp

theorem norm_log_derivative_of_motion {Ξ : T → Type*} [∀ t, TopologicalSpace (Ξ t)]
    {Z : ∀ t, FlatCover F (Ξ t)} (hne : (wholeValues (Z a) ρ).Nonempty) (hp : 0 < wholeEnergy (Z a) ρ)
    (hM : 0 ≤ M) (h : ∀ R : ℝ, M < R → ∀ᶠ t in 𝓝 a, ∃ φ : MarkedMotion (Z a) (Z t),
      φ.forward.BeltramiBound (R*dist t a)) :
    ‖fderiv ℝ (fun t => Real.log (wholeEnergy (Z t) ρ)) a‖ ≤ 2*M := by
  refine norm_derivative_of_disk_bounds hM fun R hR => ?_
  have hc : ContinuousAt (fun t => R*dist t a) a := continuousAt_const.mul (continuousAt_id.dist continuousAt_const)
  filter_upwards [h R hR,hc.eventually_lt continuousAt_const (show R*dist a a < 1 by simp)] with t ht hsmall
  obtain ⟨φ,hφ⟩ := ht
  exact (φ.disk_bound (mul_nonneg (hM.trans hR.le) dist_nonneg) hsmall hφ hne hp).2

end ZilberPink.Energy.Cut
