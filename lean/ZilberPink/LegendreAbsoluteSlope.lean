import ZilberPink.LegendreAbsoluteEnd

/-!
# The elliptic quadratic slope and its Galois conjugates
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open PlaneGraph
namespace Absolute

variable (σ : ℂ ≃+* ℂ) {x : ℂ} (hx : x ∉ twice) {T : Mat 2}

include hx in
theorem eigenvalue (h : Matches T (slope x) (slope x)) :
    deRhamMap x x T 0 0 = T 1 0 * slope x + T 1 1 := by
  let F := PlaneGraph.frame x x
  let z := T 1 0 * slope x + T 1 1
  have he : F 0 0 = slope x * F 1 0 := rfl
  have hu (i : Fin 2) : (T*F) i 0 = z * F i 0 := by
    rw [Matrix.mul_apply,Fin.sum_univ_two,he]
    fin_cases i
    · change T 0 0 * (slope x * F 1 0) + T 0 1 * F 1 0 = z * F 0 0
      rw [he]
      unfold z Matches at *
      linear_combination F 1 0 * h
    · change T 1 0 * (slope x * F 1 0) + T 1 1 * F 1 0 = z * F 1 0
      unfold z
      ring
  change (F⁻¹*T*F) 0 0 = z
  rw [mul_assoc,Matrix.mul_apply,Fin.sum_univ_two,hu,hu]
  have hg : (F⁻¹ * F) 0 0 = 1 := by
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (PlaneGraph.det_frame hx))]
    rfl
  rw [Matrix.mul_apply,Fin.sum_univ_two] at hg
  linear_combination z * hg

include hx in
theorem conjugate_eigenvalue (ht : Rational T) (h : Matches T (slope x) (slope x)) :
    σ (T 1 0 * slope x + T 1 1) = twist σ x x T 1 0 * slope (σ x) + twist σ x x T 1 1 := by
  have he := eigenvalue (off σ hx) (endomorphism σ hx ht h).2
  rw [comparison_twist σ hx hx] at he
  change σ (deRhamMap x x T 0 0) = _ at he
  rwa [eigenvalue hx h] at he

theorem conjugate_slope (h : x ∈ exceptional) :
    ∃ a b : ℚ, a ≠ 0 ∧ σ (slope x) = (a:ℂ)*slope (σ x)+b := by
  have hx : x ∉ twice := by simp [twice,h.1,h.2.1]
  obtain ⟨u,v,e,he,hq⟩ := PeriodSquare.fixed_matrix (positive hx) h.2.2
  have hm : Matches e.l (slope x) (slope x) := by
    simpa [Matches,he,pow_two] using hq.symm
  have ht := (endomorphism σ hx e.l_rat hm).1
  obtain ⟨a,ha⟩ := ht 1 0
  obtain ⟨b,hb⟩ := ht 1 1
  have hz := conjugate_eigenvalue σ hx e.l_rat hm
  rw [← ha,← hb,he] at hz
  have hh : σ (slope x) = (a:ℂ)*slope (σ x)+b := by simpa using hz
  refine ⟨a,b,?_,hh⟩
  intro h₀
  rw [h₀,Rat.cast_zero,zero_mul,zero_add,← map_ratCast σ b] at hh
  have hp := positive hx
  rw [σ.injective hh] at hp
  exact lt_irrefl (0:ℝ) hp

theorem affine_slope (h : x ∈ exceptional) :
    ∃ a b : ℚ, a ≠ 0 ∧ slope x = (a:ℂ)*slope (σ x)+b := by
  obtain ⟨a,b,ha,he⟩ := conjugate_slope σ h
  obtain ⟨c,d,hd⟩ := h.2.2
  change (slope x)^2 = (c:ℂ)*slope x+d at hd
  have hh := congrArg σ hd
  simp only [map_pow,map_mul,map_add,map_ratCast] at hh
  have hu : (σ (slope x)-slope x)*(σ (slope x)+slope x-c) = 0 := by
    linear_combination hh-hd
  rcases mul_eq_zero.mp hu with hp | hp
  · exact ⟨a,b,ha,(sub_eq_zero.mp hp).symm.trans he⟩
  refine ⟨-a,c-b,neg_ne_zero.mpr ha,?_⟩
  push_cast
  linear_combination hp - he

end Absolute
end
end ZilberPink.Legendre
