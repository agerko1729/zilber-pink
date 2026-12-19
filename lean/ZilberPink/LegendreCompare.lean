import ZilberPink.LegendreSolutions

/-!
# Integral comparison of the elliptic solutions on each overlap
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Patch

variable {z : ℂ}

variable {i j : Patch}

theorem sol_transition (hi : z ∈ i.region) (hj : z ∈ j.region) :
    act (transition i j z) (j.sol z) = i.sol z := by
  by_cases he : i = j
  · subst j
    rw [transition_self,act_one]
  have h := overlap hi hj he
  rw [j.sol_sheet h,← act_mul,transition,inv_mul_cancel_right,i.sol_sheet h]

theorem near_sol_transition (hi : z ∈ i.region) (hj : z ∈ j.region) :
    ∀ᶠ w in 𝓝 z, act (transition i j z) (j.sol w) = i.sol w := by
  filter_upwards [i.isOpen.mem_nhds hi,j.isOpen.mem_nhds hj,near_transition hi hj] with w hu hv he
  rw [← he,sol_transition hu hv]

theorem mobius (hi : z ∈ i.region) (hj : z ∈ j.region) :
    let g : ZMat := transition i j z
    (g 0 0 : ℂ) * j.value z + g 0 1 = i.value z * ((g 1 0 : ℂ) * j.value z + g 1 1) := by
  let g : ZMat := transition i j z
  have hg (n : Fin 2) : (g n 0 : ℂ) * (j.value z * j.b z) + g n 1 * j.b z = i.sol z n := by
    have h := congrFun (sol_transition hi hj) n
    rw [act,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h
    exact h
  have ha := hg 0
  have hb := hg 1
  change _ = i.value z * i.b z at ha
  change _ = i.b z at hb
  change (g 0 0 : ℂ) * j.value z + g 0 1 = i.value z * ((g 1 0 : ℂ) * j.value z + g 1 1)
  apply mul_right_cancel₀ (j.b_ne hj)
  linear_combination ha - i.value z * hb

end Patch
end
end ZilberPink.Legendre
