import ZilberPink.AAISpaces

/-!
# Griffiths transversality for a sum of holomorphic frames
-/

namespace ZilberPink.Coordinates.DirectImage

open Set Filter Segre
open scoped Topology

variable {q r d : ℕ} {a : Fin r → ℤ} {H B : Fin q → Vec d → Mat r}

theorem horizontal_diag (h : ∀ i, HorizontalFrame a (H i) (B i)) :
    HorizontalFrame (labels a q) (fun t => diag (fun i => H i t))
      (fun t => diag (fun i => B i t)) where
  analytic x y := by
    obtain ⟨i,u,rfl⟩ := all_index x
    obtain ⟨j,v,rfl⟩ := all_index y
    simp only [diag_apply]
    split_ifs
    · exact (h i).analytic u v
    exact analyticAt_const
  flags := by
    filter_upwards [eventually_all.mpr fun i => (h i).flags] with t ht
    refine ⟨diag_det_ne fun i => (ht i).1, fun p => ?_⟩
    ext v
    simp only [mem_step, (ht _).2 p]
  horizontal v j := by
    obtain ⟨i,b,rfl⟩ := all_index j
    rw [mem_step, labels_index]
    intro k
    change (fun l => fderiv ℂ (fun t => diag (fun s => B s t) (index k l) (index i b)) 0 v) ∈ _
    by_cases he : k = i
    · subst k
      simp only [diag_apply, if_true]
      exact (h i).horizontal v b
    simp only [diag_apply, if_neg he, fderiv_const_apply, ContinuousLinearMap.zero_apply]
    exact ⟨0,fun _ _ => rfl, Matrix.mulVec_zero _⟩

end ZilberPink.Coordinates.DirectImage
