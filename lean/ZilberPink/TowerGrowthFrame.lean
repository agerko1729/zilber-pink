import ZilberPink.TowerBasisIntegral
import ZilberPink.TowerGrowthControl
import ZilberPink.TowerGrowthDual

/-! # The dual frame for an ordered collection of weights -/

namespace ZilberPink.Coordinates.JointCusp

open Module Matrix NormedSpace WeightEstimate Tower

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {N : Fin k → Mat r}
    {D : FaceSystem N} {T : List (Tower.Index k)}
    {b : Basis (Fin r) ℂ (Vec r)} {m : Fin r → Tower.Index k → ℤ}

theorem Tower.factor_neg (y : Tower.Index k → ℝ) (a : Tower.Index k → ℤ) (T : List (Tower.Index k)) :
    factor y (-a) T = (factor y a T)⁻¹ := by
  induction T with
  | nil => simp [factor]
  | cons I T ih => simp [factor,ih,mul_comm]

theorem Tower.real_coord (hr : ∀ i, star (b i) = b i) (i : Fin r) (u : Vec r) :
    star (b.coord i u) = b.coord i (star u) := by
  classical
  conv_rhs => rw [← b.sum_repr u]
  simp only [star_sum,star_smul,hr,map_sum,map_smul,Basis.coord_apply,
    Basis.repr_self_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  simp

theorem Pencils.tower_dual (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N)
    (hb : D.Adapted T b m) (hr : ∀ i, star (b i) = b i) (i : Fin r) :
    ∃ v ∈ D.intersection T (-m i), star v = v ∧ ∀ u, pairing Q u v = b.coord i u := by
  have hf (I : Tower.Index k) := h.face_shift hn I (fun _ => Complex.I) (fun j => by split <;> simp)
    (y := 0) (Metric.mem_ball_self zero_lt_one)
  obtain ⟨v,hv,he⟩ := represents_real ((hf ∅).horizontal Complex.I (by simp)).1.nondegenerate (b.coord i)
    (fun j => by rw [real_coord hr,Pi.star_single,star_one])
  refine ⟨v,(D.mem_intersection ..).mpr fun I hI => ?_,hv,he⟩
  refine (hf I).level_of_pairing (nilpotent_generator hn.commute hn.nilp _) (hn.rational_ray _ (starRingAut (R := ℂ)))
    (D.chains I) (-m i I) v fun u hu => ?_
  rw [he]
  exact (hb I hI _ u).mp hu i (by simp)

noncomputable def Tower.normSq (b : Basis (Fin r) ℂ (Vec r)) (m : Fin r → Tower.Index k → ℤ)
    (y : Tower.Index k → ℝ) (T : List (Tower.Index k)) (v : Vec r) :=
  ∑ i, factor y (m i) T * ‖b.coord i v‖^2

end ZilberPink.Coordinates.JointCusp
