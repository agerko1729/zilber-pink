import ZilberPink.VolumeGrid
import ZilberPink.VolumeSubmodular
import ZilberPink.VolumeQuadratic

/-!
# Telescoping the squared distances on the two grids
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

variable (a b z : X)

theorem U_step {x y : ℝ} (h : x ≤ y) :
    V.U a b x - 2*(y-x)*V.F a b x ≤ V.U a b y := by
  let f (t : ℝ) := V.U a b t + t*(2*V.F a b x)
  have hf (t : ℝ) : HasDerivAt f (-(2*V.F a b t) + 1*(2*V.F a b x)) t :=
    (V.U_deriv a b t).add ((hasDerivAt_id t).mul_const _)
  have hm : MonotoneOn f (Ici x) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hf t).deriv]; linarith only [V.F_anti a b (interior_subset ht)])
  have he := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
  unfold f at he
  linarith only [he]

def potential (l h : ℝ) (n : ℕ) : ℝ :=
  let t := l+(n+1:ℕ)*h
  V.E (V.grid a b l h n) z + V.E (V.grid a b l h (n+1)) z - V.E (V.pairMeet a b t) z +
    V.E (V.sh (-t) b) z - V.U a b (2*t)/2

theorem grid_step (l : ℝ) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    V.potential a b z l h (n+1) ≤ V.potential a b z l h n := by
  let t := l+(n+1:ℕ)*h
  have hx : l+(n+2:ℕ)*h = t+h := by unfold t; push_cast; ring
  have he := V.E_submod (V.grid a b l h n) (V.pairMeet a b (l+(n+2:ℕ)*h)) z
  rw [V.grid_meet a b hh n,V.E_shift,V.pairMeet_value] at he
  have hs := V.U_step a b (show 2*t ≤ 2*(t+h) by linarith)
  unfold potential
  rw [show n+1+1=n+2 by omega,grid,hx]
  rw [hx] at he
  simp only [← show t = l+(n+1:ℕ)*h from rfl,V.E_shift] at he ⊢
  linarith only [he,hs]

end Volume

end
end ZilberPink.Transport
