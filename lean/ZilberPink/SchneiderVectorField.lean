import ZilberPink.SchneiderRecurrence
import ZilberPink.SchneiderSignal

/-!
# Differentiating the elliptic recurrence
-/

namespace ZilberPink.Schneider

open Filter Set RatioLog
open scoped Topology
noncomputable section

variable {a h d b x y v w z s : ℂ} {X Y U V : ℂ → ℂ}

private theorem deriv_increment {W : ℂ → ℂ} (hU : HasDerivAt U (s*x) z) (hV : HasDerivAt V (s*y) z)
    (hW : HasDerivAt W (s*w) z) (a h d : ℂ) (i j : ℕ) :
    HasDerivAt (fun t => increment a h d i j (U t) (V t) (W t)) (s*increment a h d i j x y w) z := by
  have hg := ((hV.const_mul 6).add (hW.const_mul h)).const_mul (j:ℂ)
  exact (((hU.const_mul ((i:ℂ)*a)).add hg).const_mul d).congr_deriv (by unfold increment; ring)

private theorem deriv_pair (hx : HasDerivAt X (s*d*a*Y z) z) (hy : HasDerivAt Y (s*d*(6*(X z)^2+h)) z) (i j : ℕ) :
    HasDerivAt (fun t => X t^i*Y t^j)
      (s*increment a h d i j (X z^(i-1)*Y z^(j+1)) (X z^(i+2)*Y z^(j-1)) (X z^i*Y z^(j-1))) z :=
  ((hx.pow i).mul (hy.pow j)).congr_deriv (by simp only [increment,pow_add,Pi.pow_apply]; ring)

theorem deriv_flow (hx : HasDerivAt X (s*d*a*Y z) z) (hy : HasDerivAt Y (s*d*(6*(X z)^2+h)) z)
    (hu : HasDerivAt U (s*b*a*V z) z) (hv : HasDerivAt V (s*b*(6*(U z)^2+h)) z) (r i j k l : ℕ) :
    HasDerivAt (fun t => flow a h d b (X t) (Y t) (U t) (V t) r i j k l)
      (s*flow a h d b (X z) (Y z) (U z) (V z) (r+1) i j k l) z := by
  induction r generalizing i j k l with
  | zero =>
    exact ((deriv_pair hx hy i j).mul (deriv_pair hu hv k l)).congr_deriv (by simp only [flow,increment]; ring)
  | succ r ih =>
    have hl := deriv_increment (ih (i-1) (j+1) k l) (ih (i+2) (j-1) k l) (ih i (j-1) k l) a h d i j
    have hr := deriv_increment (ih i j (k-1) (l+1)) (ih i j (k+2) (l-1)) (ih i j k (l-1)) a h b k l
    exact (hl.add hr).congr_deriv (mul_add ..).symm

namespace Curve

variable (D : Curve)

theorem y_deriv (hz : z ∉ D.L.lattice) (hne : D.yFn z ≠ 0) :
    HasDerivAt D.yFn ((6*D.xFn z ^ 2-D.G/2)/D.w) z := by
  have h := (D.y_analytic hz).differentiableAt.hasDerivAt
  have hx := D.x_deriv hz
  have he : (fun z => D.yFn z ^ 2) =ᶠ[𝓝 z] (fun z => 4*D.xFn z ^ 3-D.G*D.xFn z-D.H) := by
    filter_upwards [D.L.isClosed_lattice.isOpen_compl.mem_nhds hz] with t ht
    simpa [cubic] using D.cubic_eval ht
  have hh := (h.pow 2).unique (((((hx.pow 3).const_mul 4).sub (hx.const_mul D.G)).sub_const D.H).congr_of_eventuallyEq he)
  refine h.congr_deriv ?_
  apply mul_left_cancel₀ hne
  norm_num at hh
  field_simp [D.hw] at hh ⊢
  linear_combination hh

end Curve
end
end ZilberPink.Schneider
