import ZilberPink.QuadraticSliceLoops
import ZilberPink.AALLine

/-!
# Quadratic slices through every point with a fixed arithmetic origin

The direction is fixed. The dilation grows at most linearly in the
norm of the point. The parameter 1 maps to the prescribed point.
-/

namespace ZilberPink.PathCover.QuadraticSlice

open Coordinates PolynomialOpen AffinePrincipal Set Function Filter
open scoped Topology
noncomputable section

variable {d : ℕ} {p : Poly d} (q : AffinePrincipal.region p) (a : Vec d) (x : AffinePrincipal.region p)

def endTerm := x.val - (q.val + a)

theorem vector_one : vector q a (endTerm q a x) 1 = x.val := by simp [vector,endTerm]

theorem one_valid : (1 : ℂ) ∉ poles q a (endTerm q a x) :=
  (valid _ _ _ _).mpr (by rw [vector_one]; exact x.property)

private theorem norm_small (n : ℕ) (hn : 0 < n) (hx : ‖x.val‖ ≤ n) :
    ‖((n:ℂ)^2)⁻¹ • endTerm q ((n:ℂ) • a) x‖ ≤ (1 + ‖q.val‖ + ‖a‖) / n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hq := mul_le_mul_of_nonneg_right h (norm_nonneg q.val)
  have ha := norm_add_le q.val ((n:ℂ) • a)
  rw [norm_smul,Complex.norm_natCast] at ha
  have hb : ‖endTerm q ((n:ℂ) • a) x‖ ≤ n * (1 + ‖q.val‖ + ‖a‖) := by
    unfold endTerm
    nlinarith only [norm_sub_le x.val (q.val + (n:ℂ) • a),hx,hq,ha]
  rw [norm_smul,norm_inv,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ ((n:ℝ)^2)⁻¹ * (n * (1 + ‖q.val‖ + ‖a‖)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp

theorem exists_dilation (L : AffineSlice p) (w : punctured L.P) :
    ∃ N : ℕ, 0 < N ∧ ∀ (x : AffinePrincipal.region p) (n : ℕ), N ≤ n → ‖x.val‖ ≤ n →
      let a := (n:ℂ) • L.velocity
      let b := endTerm (L.inc w) a x
      Surjective (FundamentalGroup.map (inc (L.inc w) a b) (center (L.inc w) a b)) := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (loops_near L w)
  let q := L.inc w
  obtain ⟨N,hN⟩ := exists_nat_gt ((1 + ‖q.val‖ + ‖L.velocity‖) / ε)
  have hN' : 0 < N := Nat.cast_pos.mp ((show 0 < (1 + ‖q.val‖ + ‖L.velocity‖) / ε by positivity).trans hN)
  refine ⟨N,hN',fun x n hn hx => ?_⟩
  let a := (n:ℂ) • L.velocity
  let b := endTerm q a x
  have hp : 0 < n := hN'.trans_le hn
  have hreal : (0:ℝ) < n := Nat.cast_pos.mpr hp
  have hc : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have ht : (1 + ‖q.val‖ + ‖L.velocity‖) / n < ε := by
    apply (div_lt_iff₀ hreal).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hh : ((n:ℂ)^2)⁻¹ • b ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball,dist_zero_right]
    exact (norm_small q L.velocity x n hp hx).trans_lt ht
  have hl := he hh (n:ℂ) hc
  rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero _ hc),one_smul] at hl
  exact hl

theorem exists_slices {p : Poly (d+1)} (hp : p ≠ 0) :
    ∃ (q : AffinePrincipal.region p) (u : Vec (d+1)) (N : ℕ), (∀ i, IsAlgebraic ℚ (q.val i)) ∧
      (∀ i, IsAlgebraic ℚ (u i)) ∧ 0 < N ∧ ∀ (x : AffinePrincipal.region p) (n : ℕ), N ≤ n → ‖x.val‖ ≤ n →
        let a := (n:ℂ) • u
        let b := endTerm q a x
        ∀ t, Surjective (FundamentalGroup.map (regular q a b).onPoints t) := by
  obtain ⟨L,hL⟩ := exists_arithmetic_affineSlice hp
  have ht : IsOpen {z : Vec 1 | z 0 ∈ punctured L.P} := (isOpen_punctured L.P).preimage (continuous_apply (0 : Fin 1))
  obtain ⟨z,hz,ha,_⟩ := mem_closure_iff_nhds.mp
    (Specialization.algebraic_dense (fun _ : Fin 1 => L.w.val)) _
    (ht.mem_nhds (show (fun _ : Fin 1 => L.w.val) ∈ {z : Vec 1 | z 0 ∈ punctured L.P} from L.w.property))
  let w : punctured L.P := ⟨z 0,hz⟩
  obtain ⟨N,hN,hn⟩ := exists_dilation L w
  refine ⟨L.inc w,L.velocity,N,fun i => ?_,hL.2.1,hN,fun x n h h' => loops_of_inc _ _ _ hp (hn x n h h')⟩
  rw [L.formula]
  exact (hL.1 i).add ((ha 0).mul (hL.2.1 i))

end
end ZilberPink.PathCover.QuadraticSlice
