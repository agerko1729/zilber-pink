import ZilberPink.ACDModel
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Recovery on one negative quotient

The imaginary part of the logarithmic coordinate is unbounded.
Separating its contribution from a real tensor forces the
corresponding part of the nilpotent action to vanish.
-/

namespace ZilberPink.Coordinates.WeightDescent.Model

open Filter
open scoped Topology

variable {I α : Type} [Fintype I] (D : Model I) {j : ℕ} {a : Space I}
    {l : Filter α} [l.NeBot] {u : α → Space I} {z : α → ℂ}

omit [Fintype I] in
private theorem expand (v : Space I) (z : ℂ) :
    z.re • v + Complex.I • (z.im • v) = z • v := by
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul]
  rw [mul_left_comm,← mul_assoc,← add_mul,Complex.re_add_im]

theorem step (hj : j < D.d) (ha : a ∈ D.W) (ha' : star a = a) (hp : D.P j a = 0)
    (hn : D.J j (D.N a) = 0) (hz : Tendsto (fun x => (z x).im) l atTop)
    (he : ∀ᶠ x in l, star (u x) = u x ∧ D.J j (u x) = D.J j a)
    (ht : Tendsto (fun x => D.P (j+1) (u x + z x • D.N a)) l (𝓝 0)) :
    D.J (j+1) (D.N a) = 0 ∧ ∃ b, Tendsto (fun x => D.J (j+1) (u x)) l (𝓝 b) := by
  obtain ⟨L,hL⟩ := D.exists_recovery hj
  let A := fun x => (z x).im • a
  let B := fun x => u x - a + (z x).re • D.N a
  have hrec : ∀ᶠ x in l, L (D.P (j+1) (u x + z x • D.N a) - D.P (j+1) a) =
      (D.J (j+1) (B x),(z x).im • D.J (j+1) (D.N a)) := by
    filter_upwards [he] with x hx
    have hA : A x ∈ D.W := (D.W.restrictScalars ℝ).smul_mem _ ha
    have hpa : D.P j (A x) = 0 := by simp only [A,map_real,hp,smul_zero]
    have hna : D.J j (D.N (A x)) = 0 := by simp only [A,map_real,hn,smul_zero]
    have hsb : star (B x) = B x := by
      simp only [B,star_add,star_sub,hx.1,ha',real_smul_star (D.real _ ha')]
    have hjb : D.J j (B x) = 0 := by simp only [B,map_add,map_sub,map_real,hx.2,hn,smul_zero,sub_self,add_zero]
    have h := hL (A x) hA (real_smul_star ha' _) hpa hna (B x) hsb hjb
    have heq : B x + Complex.I • D.N (A x) = (u x + z x • D.N a) - a := by
      dsimp only [A,B]
      rw [map_real,add_assoc,expand]
      abel
    rw [heq,map_sub] at h
    simpa only [A,map_real] using h
  let q := L (0 - D.P (j+1) a)
  have hlim : Tendsto (fun x => (D.J (j+1) (B x),(z x).im • D.J (j+1) (D.N a))) l (𝓝 q) :=
    ((L.continuous_of_finiteDimensional.tendsto _).comp (ht.sub_const _)).congr' hrec
  have hs := (tendsto_inv_atTop_zero.comp hz).smul (continuous_snd.tendsto q |>.comp hlim)
  have h₀ : Tendsto (fun _ : α => D.J (j+1) (D.N a)) l (𝓝 0) := by
    rw [zero_smul] at hs
    refine hs.congr' ?_
    filter_upwards [hz.eventually (eventually_gt_atTop 0)] with x hx
    exact inv_smul_smul₀ hx.ne' _
  have hN := tendsto_nhds_unique tendsto_const_nhds h₀
  refine ⟨hN,q.1 + D.J (j+1) a,?_⟩
  have hh := ((continuous_fst.tendsto q).comp hlim).add_const (D.J (j+1) a)
  simpa only [Function.comp_apply,B,map_add,map_sub,map_real,hN,smul_zero,add_zero,sub_add_cancel] using hh

end ZilberPink.Coordinates.WeightDescent.Model
