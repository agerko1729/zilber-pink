import ZilberPink.ACHParameter
import ZilberPink.ACHNilpotent

/-!
# Branches of the untwisted filtration

The monodromy on column coordinates acts by the inverse
of the transport around the positively oriented loop.
-/

namespace ZilberPink.Coordinates.HodgeMinors

open Filter Matrix Plucker NormedSpace PuncturedLine Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {H : ℂ → Mat r} {N B : Mat r} {k : ℝ} {m : ℕ}

def phase (N : Mat r) (z : ℂ) := exp (z • N)

theorem phase_add (N : Mat r) (z t : ℂ) : phase N (z+t) = phase N z * phase N t := by
  unfold phase
  rw [add_smul,Matrix.exp_add_of_commute _ _ (((Commute.refl N).smul_left z).smul_right t)]

theorem phase_neg_mul (N : Mat r) (z : ℂ) : phase N (-z) * phase N z = 1 := by
  rw [← phase_add,neg_add_cancel,phase,zero_smul,exp_zero]

theorem phase_det (N : Mat r) (z : ℂ) : (phase N z).det ≠ 0 := by
  have he := congrArg Matrix.det (phase_neg_mul N z)
  rw [det_mul,det_one] at he
  exact right_ne_zero_of_mul_eq_one he

theorem phase_analytic (hN : IsNilpotent N) (z : ℂ) : AnalyticAt ℂ (phase N) z := by
  refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
  obtain ⟨p,hp⟩ := LogPolynomial.Frame.exp_nilpotent hN i j
  have he (t : ℂ) : phase N t i j =
      ∑ l ∈ Finset.range (p.natDegree+1), (p.coeff l).val 0 * t^l := by
    change exp (t • N) i j = _
    rw [show exp (t • N) i j = LogPolynomial.evaluate 0 t p from (hp 0 t).symm]
    exact Polynomial.eval₂_eq_sum_range ..
  simp_rw [he]
  exact Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.fun_mul (analyticAt_id.pow _)

theorem value_transport {d : ℕ} (w : ℤ) (L : ℤ) {A : Mat r}
    (hA : A.conjTranspose * formMatrix Q * A = formMatrix Q) (e : Rows r d) (B : Mat r) :
    value w Q L (wedge e (A * B)) = value w Q L (wedge e B) := by
  unfold value
  rw [wedge_mul,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,← power_adjoint,← power_mul,← power_mul]
  rw [show (Q.map (algebraMap ℚ ℂ)).transpose = formMatrix Q from rfl,hA]

structure Halfplane (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (H : ℂ → Mat r) (k : ℝ) (m : ℕ) (N : Mat r) : Prop where
  pos : 0 < k
  nilp : IsNilpotent N
  horizontal : ∀ z ∈ upper, HorizontalAt w a Q H z
  shift : ∀ z ∈ upper, exp N * H (z + ((m * stride k : ℝ) : ℂ)) = H z
  isometry : (exp N).conjTranspose * formMatrix Q * exp N = formMatrix Q

def diskFrame (H : ℂ → Mat r) (k : ℝ) (m : ℕ) := H ∘ logParameter k m ∘ Complex.log

variable (h : Halfplane w a Q H k m N)
include h

theorem Halfplane.branch {x : ℂ} (hx : x ≠ 0) (hs : ‖x‖ < 1) :
    HasBranch w a Q (diskFrame H k m) (phase N ∘ logCoord) x := by
  obtain ⟨g,hg,hg'⟩ := exists_logBranch hx hs
  let D := logParameter k m ∘ g
  let T := fun t => phase N (turn⁻¹ * g t)
  have hd : AnalyticAt ℂ D x := (analytic_logParameter ..).comp hg
  have hT : AnalyticAt ℂ T x := (phase_analytic h.nilp _).comp (analyticAt_const.fun_mul hg)
  refine ⟨H ∘ D,T,hT,?_⟩
  filter_upwards [hg',hd.eventually_analyticAt] with t ht hd'
  have hp : ‖Complex.exp (Complex.log t)‖ ≤ 1 := by rw [Complex.exp_log ht.1]; exact ht.2.1
  have he := (Complex.exp_log ht.1).trans ht.2.2.symm
  have hu : D t ∈ upper := logParameter_mem h.pos m (he ▸ hp)
  refine ⟨horizontal_comp (h.horizontal _ hu) hd',?_,fun d e => ?_⟩
  · apply periodic_of_exp (F := fun z => phase N (turn⁻¹ * z) * H (logParameter k m z)) _ hp he
    intro z hz
    dsimp only
    rw [mul_add,inv_mul_cancel₀ turn_ne,phase_add,show phase N 1 = exp N by simp [phase],
      show logParameter k m (z+turn) = _ from logParameter_translate k m z,mul_assoc,
      h.shift _ (logParameter_mem h.pos m hz)]
  apply periodic_of_exp (F := fun z => value w Q (level a e) (wedge e (H (logParameter k m z)))) _ hp he
  intro z hz
  dsimp only
  rw [show logParameter k m (z+turn) = _ from logParameter_translate k m z,
    ← h.shift _ (logParameter_mem h.pos m hz),value_transport _ _ h.isometry]

end
end ZilberPink.Coordinates.HodgeMinors
