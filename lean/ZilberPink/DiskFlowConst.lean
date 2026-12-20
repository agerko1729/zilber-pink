import ZilberPink.DiskFlowSum

/-!
# Horizontal comparisons are constant between two fundamental frames
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace DiskFlow

open Metric
variable {r : ℕ} {x : ℂ} {R K : ℝ} {A : ℂ → Mat r}

variable {B U W F : ℂ → Mat r} {z : ℂ}

def Fundamental (A U : ℂ → Mat r) (x : ℂ) := (U x).det ≠ 0 ∧ HasDerivAt U (A x * U x) x

def Between (A B F : ℂ → Mat r) (x : ℂ) := HasDerivAt F (B x * F x - F x * A x) x

theorem exists_fundamental (h : AnalyticAt ℂ A x) :
    ∃ F : ℂ → Mat r, F x = 1 ∧ ∀ᶠ z in 𝓝 x, Fundamental A F z := by
  obtain ⟨F,h₀,hF⟩ := exists_near h
  have hh : ContinuousAt (fun z => (F z).det) x :=
    continuous_id.matrix_det.continuousAt.comp hF.self_of_nhds.continuousAt
  exact ⟨F,h₀,(hh.eventually_ne (by simp [h₀])).and hF⟩

def connect (U W : ℂ → Mat r) (M : Mat r) (z : ℂ) := W z * M * (U z)⁻¹

theorem Fundamental.connects (h : Fundamental A U z) (k : Fundamental B W z) (M : Mat r) :
    Between A B (connect U W M) z :=
  horizontal_of_frames M h.2 k.2 h.1 (Eventually.of_forall fun _ => rfl)

theorem Fundamental.constant (h : Fundamental A U z) (k : Fundamental B W z) (f : Between A B F z) :
    HasDerivAt (fun t => (W t)⁻¹ * F t * U t) 0 z := by
  apply (((inverse_derivative k.2 k.1).fun_mul f).fun_mul h.2).congr_deriv
  simp only [neg_mul,mul_assoc,(W z).mul_nonsing_inv (isUnit_iff_ne_zero.mpr k.1),mul_one,
    mul_sub,add_mul,sub_mul]
  abel

theorem connected_germ (h : ∀ᶠ t in 𝓝 z, Fundamental A U t) (k : ∀ᶠ t in 𝓝 z, Fundamental B W t)
    (f : ∀ᶠ t in 𝓝 z, Between A B F t) : F =ᶠ[𝓝 z] connect U W ((W z)⁻¹ * F z * U z) := by
  obtain ⟨R,hR,ht⟩ := Metric.mem_nhds_iff.mp (h.and (k.and f))
  have hd (w : ℂ) (hw : w ∈ ball z R) := (ht hw).1.constant (ht hw).2.1 (ht hw).2.2
  filter_upwards [ball_mem_nhds z hR] with w hw
  have he := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z R).isPreconnected
    (fun _ hu => (hd _ hu).differentiableAt.differentiableWithinAt)
    (fun _ hu => (hd _ hu).deriv) (mem_ball_self hR) hw
  change (W z)⁻¹ * F z * U z = (W w)⁻¹ * F w * U w at he
  rw [connect,he]
  simp only [mul_assoc,(U w).mul_nonsing_inv (isUnit_iff_ne_zero.mpr (ht hw).1.1),mul_one,
    (W w).mul_nonsing_inv_cancel_left _ (isUnit_iff_ne_zero.mpr (ht hw).2.1.1)]

end DiskFlow
end
end ZilberPink.Fuchsian
