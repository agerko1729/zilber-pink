import ZilberPink.LegendreAbsoluteEnd

/-!
# Products of two elliptic Hodge homomorphisms after conjugation
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open PlaneGraph
namespace Absolute

variable (σ : ℂ ≃+* ℂ) {x y z : ℂ} {T U : Mat 2}

theorem twist_comp (hy : y ∉ twice) (T U : Mat 2) :
    twist σ x z (U*T) = twist σ y z U * twist σ x y T := by
  have he : deRhamMap x z (U*T) = deRhamMap y z U * deRhamMap x y T := by
    simp only [deRhamMap,mul_assoc,Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (PlaneGraph.det_frame hy))]
  simp only [twist,he,map_mul,mul_assoc,Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (PlaneGraph.det_frame (off σ hy)))]

theorem Rational.mul (hu : Rational U) (ht : Rational T) : Rational (U*T) := by
  choose u he using hu
  choose t hf using ht
  intro i j
  refine ⟨u i 0 * t 0 j + u i 1 * t 1 j,?_⟩
  simp only [Rat.cast_add,Rat.cast_mul,he,hf,Matrix.mul_apply,Fin.sum_univ_two]

theorem products (hx : x ∉ twice) (hy : y ∉ twice) (ht : Rational T) (hu : Rational U)
    (h : Matches T (slope x) (slope y)) (k : Matches U (slope x) (slope y)) (i j a b : Fin 2) :
    ∃ q : ℚ, (q:ℂ) = twist σ x y T i j * twist σ x y U a b := by
  obtain rfl | ⟨e,rfl⟩ := h.zero_or_iso (positive hx).ne' (positive hy).ne' ht
  · exact ⟨0,by simp [twist,deRhamMap]⟩
  have hk : Matches (e.v * U) (slope x) (slope x) := by
    rw [← Matrix.inv_eq_right_inv e.lv]
    exact h.inverse.compose k
  have hv := (endomorphism σ hx ((show Rational e.v from e.v_rat).mul hu) hk).1
  have he : twist σ x y U = twist σ x y e.l * twist σ x x (e.v*U) := by
    rw [← twist_comp σ hx,← mul_assoc,e.lv,one_mul]
  obtain ⟨r,hr⟩ := square σ hx hy ht h i j a 0
  obtain ⟨s,hs⟩ := square σ hx hy ht h i j a 1
  obtain ⟨u,hu₀⟩ := hv 0 b
  obtain ⟨v,hv₁⟩ := hv 1 b
  refine ⟨r*u+s*v,?_⟩
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_mul,hr,hs,hu₀,hv₁,he,Matrix.mul_apply,Fin.sum_univ_two]
  ring

end Absolute
end
end ZilberPink.Legendre
