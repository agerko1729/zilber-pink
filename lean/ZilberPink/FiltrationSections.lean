import ZilberPink.PeriodFrame

/-!
# Griffiths transversality for arbitrary holomorphic sections in a flat marking
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {d r : ℕ} {a : Fin r → ℤ} {H B : Vec d → Mat r}

/-- In flat coordinates the connection on a holomorphic vector section
is ordinary differentiation. -/
def TransverseSections (a : Fin r → ℤ) (H : Vec d → Mat r) : Prop :=
  ∀ (p : ℤ) (g : Vec d → Vec r), AnalyticAt ℂ g 0 → (∀ᶠ t in 𝓝 0, g t ∈ step a (H t) p) →
    ∀ v, fderiv ℂ g 0 v ∈ step a (H 0) (p-1)

theorem HorizontalFrame.sections (h : HorizontalFrame a H B) : TransverseSections a H := by
  intro p g hg hm v
  let S : Vec d → Mat r := fun t i _ => g t i
  let C := fun t => (B t)⁻¹ * S t
  have hu := isUnit_iff_ne_zero.mpr h.flags.self_of_nhds.1
  have hS : ∀ i j, AnalyticAt ℂ (fun t => S t i j) 0 := fun i _ => analyticAt_pi_iff.mp hg i
  have hC := analytic_mul_frame (analytic_inverse_frame h.analytic h.flags.self_of_nhds.1) hS
  have he : S =ᶠ[𝓝 0] fun t => B t * C t := by
    filter_upwards [h.flags] with t ht
    rw [show C t = (B t)⁻¹ * S t from rfl,← mul_assoc,(B t).mul_nonsing_inv (isUnit_iff_ne_zero.mpr ht.1),one_mul]
  have hz (i j : Fin r) (hi : ¬ p ≤ a i) : (fun t => C t i j) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [h.flags,hm] with t ht hv
    rw [← ht.2] at hv
    exact (mem_step_iff a (B t) (isUnit_iff_ne_zero.mpr ht.1) p (g t)).mp hv i hi
  have hd : (B 0)⁻¹ * tangent S v = ((B 0)⁻¹ * tangent B v) * C 0 + tangent C v := by
    rw [tangent_congr_frame he,tangent_mul_frame h.analytic hC,mul_add,← mul_assoc,← mul_assoc,
      (B 0).nonsing_inv_mul hu,one_mul]
    exact add_comm _ _
  rw [← h.flags.self_of_nhds.2]
  apply (mem_step_iff a (B 0) hu _ _).mpr
  intro i hi
  have ht : fderiv ℂ g 0 v = (fun j => tangent S v j i) :=
    funext fun j => (DFunLike.congr_fun (fderiv_apply hg.differentiableAt j) v).symm
  rw [ht]
  change ((B 0)⁻¹ * tangent S v) i i = 0
  have hn : tangent C v i i = 0 := by
    unfold tangent
    rw [(hz i i (by omega)).fderiv_eq]
    simp
  rw [hd,Matrix.add_apply,hn,add_zero,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : p ≤ a j
  · have hl : ((B 0)⁻¹ * tangent B v) i j = 0 :=
      (mem_step_iff a (B 0) hu _ _).mp (h.horizontal v j) i (by omega)
    rw [hl,zero_mul]
  · exact mul_eq_zero_of_right _ (hz j i hj).self_of_nhds
end
end ZilberPink.Coordinates
