import ZilberPink.ACDStabilize

/-!
# Linear recovery for relative errors on a weight quotient

When the preceding quotient has stabilized, the norm on the
next quotient is bounded linearly by the norm of its Hodge
test. The constant is independent of the height.
-/

namespace ZilberPink.Coordinates.WeightDescent.Model

open Filter Set
open scoped Topology

variable {I : Type} (D : Model I) {j : ℕ}

def coordinates : Model I :=
  { D with
    P := D.J
    tests := fun _ _ _ h => h
    opposed := fun j hj a ha hr hp hn b hb he hh =>
      D.opposed j hj a ha hr (D.tests j hj.le a hp) hn b hb he (D.tests (j+1) hj _ hh) }

private theorem expand_flow (v : Space I) (z : ℂ) :
    z.re • v + Complex.I • (z.im • v) = z • v := by
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul]
  rw [mul_left_comm,← mul_assoc,← add_mul,Complex.re_add_im]

private theorem recover_complex (hj : j < D.d) {a : Space I} (ha : a ∈ D.W)
    (ha' : star a = a) (hp : D.P j a = 0) (hn : D.J j (D.N a) = 0) :
    ∃ L : Space I →ₗ[ℝ] Space I, ∀ u : Space I, star u = u → D.J j u = D.J j a → ∀ z : ℂ,
      D.J (j+1) (u + z • D.N a - a) = L (D.P (j+1) (u + z • D.N a - a)) := by
  obtain ⟨T,hT⟩ := D.exists_recovery hj
  let L : Space I →ₗ[ℝ] Space I :=
    { toFun := fun v => (T v).1 + Complex.I • (T v).2
      map_add' := by intro u v;simp [map_add,smul_add];abel
      map_smul' := by intro c v;simp only [map_smul,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,smul_add,smul_comm Complex.I c] }
  refine ⟨L,fun u hu he z => ?_⟩
  let A := z.im • a
  let B := u - a + z.re • D.N a
  have hA : A ∈ D.W := (D.W.restrictScalars ℝ).smul_mem _ ha
  have hpa : D.P j A = 0 := by simp only [A,map_real,hp,smul_zero]
  have hna : D.J j (D.N A) = 0 := by simp only [A,map_real,hn,smul_zero]
  have hsb : star B = B := by simp only [B,star_add,star_sub,hu,ha',real_smul_star (D.real _ ha')]
  have hjb : D.J j B = 0 := by simp only [B,map_add,map_sub,map_real,he,hn,smul_zero,sub_self,add_zero]
  have hh := hT A hA (real_smul_star ha' _) hpa hna B hsb hjb
  have hq : u + z • D.N a - a = B + Complex.I • D.N A := by
    dsimp only [A,B]
    rw [map_real,add_assoc,expand_flow]
    abel
  rw [hq]
  change _ = (T _).1 + Complex.I • (T _).2
  rw [hh,map_add,map_smul]

variable [Fintype I]

theorem norm_next_le (hj : j < D.d) {a : Space I} (ha : a ∈ D.W)
    (ha' : star a = a) (hp : D.P j a = 0) (hn : D.J j (D.N a) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Space I, star u = u → D.J j u = D.J j a → ∀ z : ℂ,
      ‖D.J (j+1) (u + z • D.N a)‖ ≤ C * (1 + ‖D.P (j+1) (u + z • D.N a)‖) := by
  obtain ⟨L,hL⟩ := D.recover_complex hj ha ha' hp hn
  let T := LinearMap.toContinuousLinearMap L
  let b := D.J (j+1) a - T (D.P (j+1) a)
  refine ⟨‖T‖ + ‖b‖,by positivity,fun u hu he z => ?_⟩
  let v := u + z • D.N a
  have hh : D.J (j+1) v - D.J (j+1) a = T (D.P (j+1) v) - T (D.P (j+1) a) := by
    rw [← map_sub,← map_sub,← map_sub]
    exact hL u hu he z
  have hv : D.J (j+1) v = T (D.P (j+1) v) + b := by
    rw [sub_eq_iff_eq_add] at hh
    rw [hh];unfold b;abel
  change ‖D.J (j+1) v‖ ≤ _
  rw [hv]
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (T.le_opNorm (D.P (j+1) v)) _).trans
  change ‖T‖ * ‖D.P (j+1) v‖ + ‖b‖ ≤ (‖T‖+‖b‖)*(1+‖D.P (j+1) v‖)
  nlinarith only [norm_nonneg T,mul_nonneg (norm_nonneg b) (norm_nonneg (D.P (j+1) v))]

end ZilberPink.Coordinates.WeightDescent.Model
