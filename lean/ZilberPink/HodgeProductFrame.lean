import ZilberPink.HodgeProductMatrix
import ZilberPink.PeriodFrame

/-!
# Horizontal frames of tensor products

The derivative has one term from each factor. Each term
lowers the total filtration index by at most one.
-/

namespace ZilberPink.Coordinates.HodgeProduct

noncomputable section
open Segre
variable {r s : ℕ}

open Filter
open scoped Topology

variable {a : Fin r → ℤ} {b : Fin s → ℤ}

theorem step_le {A C : Mat r} {B D : Mat s} (hC : C.det ≠ 0) (hD : D.det ≠ 0)
    (ha : ∀ p, step a A p ⊆ step a C p) (hb : ∀ p, step b B p ⊆ step b D p) (p : ℤ) :
    step (label a b) (box A B) p ⊆ step (label a b) (box C D) p := by
  rintro _ ⟨v,hv,rfl⟩
  apply (mem_step_iff _ _ (isUnit_iff_ne_zero.mpr (box_det_ne hC hD)) _ _).mpr
  intro u hu
  rw [Matrix.mulVec_mulVec,box_inv hC hD,box_mul]
  change ∑ k, box (C⁻¹*A) (D⁻¹*B) u k * v k = 0
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : p ≤ label a b k
  · obtain ⟨i,j,rfl⟩ := exists_index u
    obtain ⟨l,m,rfl⟩ := exists_index k
    simp only [label_index] at hu hk
    rw [box_index]
    by_cases hi : a i < a l
    · have he : (C⁻¹*A) i l = 0 :=
        (mem_step_iff a C (isUnit_iff_ne_zero.mpr hC) _ _).mp (ha _ (column_mem_step a A l)) i hi.not_ge
      rw [he,zero_mul,zero_mul]
    · have he : (D⁻¹*B) j m = 0 :=
        (mem_step_iff b D (isUnit_iff_ne_zero.mpr hD) _ _).mp (hb _ (column_mem_step b B m)) j (by omega)
      rw [he,mul_zero,zero_mul]
  · rw [hv k hk,mul_zero]

variable {d : ℕ} {F H : Vec d → Mat r} {G K : Vec d → Mat s}

theorem tangent_box (hf : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0)
    (hg : ∀ i j, AnalyticAt ℂ (fun t => G t i j) 0) (v : Vec d) :
    tangent (fun t => box (F t) (G t)) v = box (tangent F v) (G 0) + box (F 0) (tangent G v) := by
  ext u w
  obtain ⟨i,j,rfl⟩ := exists_index u
  obtain ⟨k,l,rfl⟩ := exists_index w
  simp only [Matrix.add_apply,box_index,tangent]
  rw [fderiv_fun_mul (hf i k).differentiableAt (hg j l).differentiableAt]
  simp [mul_comm,add_comm]

theorem horizontalFrame (hf : HorizontalFrame a H F) (hg : HorizontalFrame b K G)
    (hh : ∀ᶠ t in 𝓝 0, (H t).det ≠ 0) (hk : ∀ᶠ t in 𝓝 0, (K t).det ≠ 0) :
    HorizontalFrame (label a b) (fun t => box (H t) (K t)) (fun t => box (F t) (G t)) where
  analytic i j := (hf.analytic _ _).fun_mul (hg.analytic _ _)
  flags := by
    filter_upwards [hf.flags,hg.flags,hh,hk] with t h₁ h₂ h₃ h₄
    exact ⟨box_det_ne h₁.1 h₂.1,fun p => Set.Subset.antisymm
      (step_le h₃ h₄ (fun q => (h₁.2 q).subset) (fun q => (h₂.2 q).subset) p)
      (step_le h₁.1 h₂.1 (fun q => (h₁.2 q).superset) (fun q => (h₂.2 q).superset) p)⟩
  horizontal v w := by
    have hF := hf.flags.self_of_nhds.1
    have hG := hg.flags.self_of_nhds.1
    have hu := isUnit_iff_ne_zero.mpr hF
    have hv := isUnit_iff_ne_zero.mpr hG
    apply (mem_step_iff _ _ (isUnit_iff_ne_zero.mpr (box_det_ne hF hG)) _ _).mpr
    intro u h
    change ((box (F 0) (G 0))⁻¹ * tangent (fun t => box (F t) (G t)) v) u w = 0
    rw [tangent_box hf.analytic hg.analytic,box_inv hF hG,mul_add,box_mul,box_mul,
      (F 0).nonsing_inv_mul hu,(G 0).nonsing_inv_mul hv,Matrix.add_apply]
    obtain ⟨i,j,rfl⟩ := exists_index u
    obtain ⟨k,l,rfl⟩ := exists_index w
    simp only [label_index] at h
    simp only [box_index,Matrix.one_apply]
    have h₁ : ((F 0)⁻¹ * tangent F v) i k * (if j = l then 1 else 0) = 0 := by
      by_cases hj : j = l
      · subst l
        have he : ((F 0)⁻¹ * tangent F v) i k = 0 :=
          (mem_step_iff a _ hu _ _).mp (hf.horizontal v k) i (by omega)
        rw [he,zero_mul]
      · rw [if_neg hj,mul_zero]
    have h₂ : (if i = k then 1 else 0) * ((G 0)⁻¹ * tangent G v) j l = 0 := by
      by_cases hi : i = k
      · subst k
        have he : ((G 0)⁻¹ * tangent G v) j l = 0 :=
          (mem_step_iff b _ hv _ _).mp (hg.horizontal v l) j (by omega)
        rw [he,mul_zero]
      · rw [if_neg hi,zero_mul]
    rw [h₁,h₂,zero_add]

end
end ZilberPink.Coordinates.HodgeProduct
