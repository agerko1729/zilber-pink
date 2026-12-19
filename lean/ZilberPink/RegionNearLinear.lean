import ZilberPink.FineGaussian
import ZilberPink.PointSheetCost
import ZilberPink.ReachableTests

/-!
# Small linear tests for dyadic neighborhoods
-/

namespace ZilberPink.Precision.RegionNear

open Set Function MvPolynomial Metric Coordinates Separation
noncomputable section

variable {n : ℕ}

def axes : Finset ℂ := {1,-1,Complex.I,-Complex.I}

theorem norm_axis {a} (h : a ∈ axes) : ‖a‖ = 1 := by
  simp only [axes,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp

theorem height_axis {a} (h : a ∈ axes) : ∃ z : Gaussian.field, (z:ℂ) = a ∧ HeightLE z 0 := by
  obtain ⟨i,hi,_⟩ := Gaussian.clearI
  have he : HeightLE i 0 := (show Clear Gaussian.field 1 0 (i:ℂ) from hi.symm ▸ Gaussian.clearI).height (by decide) (by decide : 1 ≤ 2^0)
  simp only [axes,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨1,rfl,HeightLE.one _⟩
  · exact ⟨-1,rfl,(HeightLE.one _).neg⟩
  · exact ⟨i,hi,he⟩
  exact ⟨-i,congrArg Neg.neg hi,he.neg⟩

theorem axis_test {a} (h : a ∈ axes) (i : Fin n) {v : Gaussian.field} {b : ℕ} (hb : HeightLE v b) :
    C a * X i - C (v:ℂ) ∈ tests (Fin n) (Module.finrank ℚ Gaussian.field + b + 1) := by
  classical
  obtain ⟨z,rfl,hz⟩ := height_axis h
  refine ⟨Gaussian.field,inferInstance,inferInstance,algebraMap Gaussian.field ℂ,C z * X i - C v,by omega,?_,?_,by simp⟩
  · refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_) <;> simp
  intro e
  have hx : HeightLE ((C z * X i : MvPolynomial _ Gaussian.field).coeff e) 0 := by
    rw [coeff_C_mul,coeff_X']
    split <;> first | rw [mul_one]; exact hz | rw [mul_zero]; exact HeightLE.zero _
  have hc : HeightLE ((C v : MvPolynomial _ Gaussian.field).coeff e) b := by
    rw [coeff_C]
    split <;> first | exact hb | exact HeightLE.zero _
  change HeightLE _ _
  rw [coeff_sub,sub_eq_add_neg]
  exact (hx.add hc.neg).mono (by omega)

end
end ZilberPink.Precision.RegionNear
