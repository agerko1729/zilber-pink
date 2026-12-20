import ZilberPink.PlaneBundleSection
import ZilberPink.CauchyGrowth

/-!
# Meromorphic growth of the section at infinity
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open scoped Matrix.Norms.Elementwise

namespace PlaneBundle

open RiemannCover CauchySystem Metric
open scoped ContDiff
variable {r : ℕ} {A : Atlas r}

namespace Cutoffs

variable (P : Cutoffs A)

theorem outside {z : ℂ} (hz : P.R < ‖z‖) : z ∈ A.U A.last := by
  rw [← P.last_eq]
  apply P.supported P.last
  exact subset_closure (show P.g P.last z ≠ 0 by rw [(P.outer z hz).1];exact one_ne_zero)

theorem small {z : ℂ} (hz : P.R < ‖z‖) (k : Fin r) (i : P.Index) :
    ‖P.family A.last k i z‖ ≤ 1 := by
  obtain ⟨hu,hv⟩ := P.outer z hz
  unfold family
  by_cases hi : i.1 = P.last
  · rw [hi,hu,P.last_eq,A.self _ (P.outside hz),one_mul,Matrix.one_apply]
    split <;> simp
  rw [hv i.1 hi,zero_mul,norm_zero]
  exact zero_le_one

theorem growth (T : Current P.system) : A.PolynomialGrowth (P.assemble T) := by
  obtain ⟨d,c,hc,h⟩ := T.growth
  refine ⟨d,max 1 (P.R+1),c,fun z hz => ?_⟩
  have h₁ : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz.le
  have h₂ : P.R+1 < ‖z‖ := (le_max_right _ _).trans_lt hz
  have h₃ := P.outside (z:=z) ((lt_add_one _).trans h₂)
  rw [P.coord_assemble T h₃]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => h z _ h₁ (P.solves_near i h₃) fun t ht => ?_
  have hd : ‖t-z‖ ≤ 1 := (disk z).dist_le ht
  have hv : P.R < ‖t‖ := by rw [norm_sub_rev] at hd;linarith only [h₂,hd,norm_sub_norm_le z t]
  exact ⟨P.solves i (P.outside hv),P.small hv i⟩

end Cutoffs

end PlaneBundle
end
end ZilberPink.Coordinates
