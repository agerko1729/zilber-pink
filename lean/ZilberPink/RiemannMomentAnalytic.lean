import ZilberPink.RiemannMomentRecover
import ZilberPink.ImplicitRoot

/-!
# Analyticity of the moment data and differentiation at a root
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Moments
open Coordinates
variable {n d m : ℕ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {u : E}
    {a : E → Param n m} {t w : E → ℂ}

theorem analytic_value (h : AnalyticAt ℂ a u) (ht : AnalyticAt ℂ t u) (hw : AnalyticAt ℂ w u)
    (b : Entry n) : AnalyticAt ℂ (fun x => value (a x) b (t x) (w x)) u := by
  unfold value
  refine Finset.analyticAt_fun_sum _ fun i _ => AnalyticAt.fun_mul ?_ (hw.fun_pow i.val)
  exact Finset.analyticAt_fun_sum _ fun j _ =>
    (analyticAt_pi_iff.mp h _).fun_mul (ht.fun_pow j.val)

theorem analytic_recover (h : AnalyticAt ℂ a u) (ht : AnalyticAt ℂ t u) (hw : AnalyticAt ℂ w u)
    (k : Fin n) (hn : value (a u) (k,some none) (t u) (w u) ≠ 0) :
    AnalyticAt ℂ (fun x => recover (a x) (t x) k (w x)) u :=
  analyticAt_pi_iff.mpr fun j => (analytic_value h ht hw (k,some (some j))).div
    (analytic_value h ht hw (k,some none)) hn

theorem factor (v : Rows d n ℂ) (k : Fin n) (i : Fin d) (w : ℂ) :
    form v (k,none) w = (w-v i k) * skip v k w i := by
  unfold form skip
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => if i = j then 1 else w - v j k) (Finset.mem_univ i)]
  simp only [↓reduceIte,one_mul]
  refine congrArg ((w-v i k) * ·) (Finset.prod_congr rfl fun j hj => ?_)
  exact (if_neg (Finset.mem_erase.mp hj).1.symm).symm

theorem Presents.deriv {A : Param n m} {z : ℂ} {v : Rows d n ℂ} (h : Presents A z v)
    (k : Fin n) (i : Fin d) :
    HasDerivAt (value A (k,none) z) (value A (k,some none) z (v i k)) (v i k) := by
  have he : value A (k,none) z = fun w => (w-v i k)*skip v k w i :=
    funext fun w => (h.2 _ _).trans (factor v k i w)
  have hd : DifferentiableAt ℂ (fun w => skip v k w i) (v i k) := by
    unfold skip
    apply DifferentiableAt.fun_finsetProd
    intro j _
    by_cases e : i = j <;> simp only [e,↓reduceIte] <;> fun_prop
  rw [he,h.den]
  simpa only [id_eq,sub_self,one_mul,zero_mul,add_zero] using
    ((hasDerivAt_id (v i k)).sub_const (v i k)).fun_mul hd.hasDerivAt

end Moments

end
end ZilberPink.RiemannCover
