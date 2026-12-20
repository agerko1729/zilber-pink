import ZilberPink.SpinGraphBranch
import ZilberPink.SpinGraphEnd

/-! A matrix preserving the lines on an open arc of the split conic is scalar. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Infinitesimal Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {T : Mat 3} {u : ℂ → ℂ} {z : ℂ}

theorem scalar_of_axis (hu : AnalyticAt ℂ u z) (hd : deriv u z ≠ 0)
    (h : ∀ᶠ t in 𝓝 z, ∃ a : ℂ, T.mulVec (axis (u t)) = a • axis (u t)) :
    T = T 2 2 • (1 : Mat 3) := by
  have hh : ∀ᶠ t in 𝓝 (u z), ∃ a : ℂ, T.mulVec (axis t) = a • axis t := by
    rw [←hu.hasStrictDerivAt.map_nhds_eq hd,eventually_map]
    exact h
  let F (i : Fin 3) (t : ℂ) := T i 0*t^2 + T i 1*t + T i 2
  have he (i : Fin 3) (t : ℂ) : F i t = F 2 t * axis t i := by
    have ha (j : Fin 3) : AnalyticOnNhd ℂ (F j) univ := by intro s _; unfold F; fun_prop
    have hb : AnalyticOnNhd ℂ (fun t => axis t i) univ := by
      intro s _
      fin_cases i <;> simp [axis] <;> fun_prop
    refine (ha i).eqOn_of_preconnected_of_eventuallyEq ((ha 2).mul hb) isPreconnected_univ (mem_univ (u z)) ?_ (mem_univ t)
    filter_upwards [hh] with s hs
    obtain ⟨a,hs⟩ := hs
    have h₁ (j : Fin 3) : F j s = a * axis s j := by
      simpa [F,mulVec,dotProduct,Fin.sum_univ_three,axis] using congrFun hs j
    simp [h₁,axis]
  have h₀ (t : ℂ) : F 0 t = F 2 t * t^2 := he 0 t
  have h₁ (t : ℂ) : F 1 t = F 2 t * t := he 1 t
  unfold F at h₀ h₁
  have h02 : T 0 2 = 0 := by simpa using h₀ 0
  have h12 : T 1 2 = 0 := by simpa using h₁ 0
  have h20 : T 2 0 = 0 := by
    linear_combination (4*h₀ 1 + 4*h₀ (-1) - h₀ 2 - h₀ (-2) - 6*h02)/24
  have h21 : T 2 1 = 0 := by
    linear_combination (2*h₀ 1 - 2*h₀ (-1) - h₀ 2 + h₀ (-2))/12
  simp only [h20,h21,h02,h12,zero_mul,zero_add,add_zero] at h₀ h₁
  have h00 : T 0 0 = T 2 2 := by linear_combination (h₀ 1 + h₀ (-1))/2
  have h01 : T 0 1 = 0 := by linear_combination (h₀ 1 - h₀ (-1))/2
  have h10 : T 1 0 = 0 := by linear_combination (h₁ 1 + h₁ (-1))/2
  have h11 : T 1 1 = T 2 2 := by linear_combination (h₁ 1 - h₁ (-1))/2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00,h01,h02,h10,h11,h12,h20,h21]

end
end ZilberPink.Fuchsian.SpinSquare
