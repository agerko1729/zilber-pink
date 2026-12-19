import ZilberPink.JointCuspGrowth
import ZilberPink.CollisionFlag

/-!
# Joint extension of the untwisted Hodge filtration at a crossing

The conclusion holds on all logarithmic branches. It does not require
comparability of the different imaginary parts.
-/

namespace ZilberPink.Coordinates.JointCusp

open HodgeMinors NormedSpace Filter Set HalfplaneProduct
open scoped Topology Matrix.Norms.Elementwise

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {N : Fin k → Mat r}

structure Unwinds (a : Fin r → ℤ) (H : Vec k × Vec d → Mat r) (N : Fin k → Mat r)
    (F : Vec k × Vec d → Mat r) : Prop where
  analytic : AnalyticAt ℂ F 0
  det : (F 0).det ≠ 0
  branches : ∀ᶠ x in 𝓝 (0:Vec k × Vec d), ∀ z, down z = x.1 →
    ∀ p, step a (action N z * F x) p = step a (H (z,x.2)) p

theorem Pencils.exists_unwinds (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (hk : 0 < k) :
    ∃ F, Unwinds a H N F := by
  obtain ⟨F,hF,hd,he⟩ := (h.endData hn hk).extension
  refine ⟨F,hF,hd,?_⟩
  filter_upwards [he,ordinary_near] with x he hx z hz p
  have hne : ∀ i, x.1 i ≠ 0 := by rw [← hz]; exact fun _ => Complex.exp_ne_zero _
  obtain ⟨hx,hy,_⟩ := hx (divisor_ne.mpr hne)
  have hzu : z ∈ upper k := by
    intro i
    apply WeightEstimate.upper_of_exp
    change ‖down z i‖ < 1
    rw [hz]
    exact (hx i).2
  have ha := (h.agree hn hzu (lifts_upper hx) (Metric.ball_subset_ball (by norm_num) hy)
    (hz.trans (down_lifts hne).symm)).1
  have hs := (he (divisor_ne.mpr hne)).2 p
  unfold disk twist at hs
  rw [← ha] at hs
  calc
    _ = (action N z).mulVec '' step a (F x) p := columnSpace_mul ..
    _ = (action N z).mulVec '' step a (action N (-z) * H (z,x.2)) p := by rw [hs]
    _ = step a (action N z * (action N (-z) * H (z,x.2))) p := (columnSpace_mul ..).symm
    _ = _ := by rw [← mul_assoc,← action_add hn.commute,add_neg_cancel,action_zero,one_mul]

end ZilberPink.Coordinates.JointCusp
