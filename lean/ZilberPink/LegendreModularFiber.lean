import ZilberPink.LegendreDeltaInvariant
import Mathlib.Analysis.Complex.OpenMapping

/-!
# The fibers of the rational Legendre j-function
-/

namespace ZilberPink.Legendre

open Function Filter Set
open scoped Topology
noncomputable section

theorem jInvariant_fiber {x y : ℂ} (hx : x ≠ 0) (hx' : x ≠ 1) (hy : y ≠ 0) (hy' : y ≠ 1)
    (he : jInvariant y = jInvariant x) :
    y = x ∨ y = S x ∨ y = T x ∨ y = S (T x) ∨ y = T (S x) ∨ y = S (T (S x)) := by
  have h₁ : 1-x ≠ 0 := sub_ne_zero.mpr hx'.symm
  have h₂ : 1-y ≠ 0 := sub_ne_zero.mpr hy'.symm
  unfold jInvariant at he
  have hh := (div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 h₂))
    (mul_ne_zero (pow_ne_zero 2 hx) (pow_ne_zero 2 h₁))).mp he
  have ht : (y-x)*(y-(1-x))*((1-x)*y+x)*((1-x)*y-1)*(x*y-(x-1))*(x*y-1) = 0 := by
    linear_combination hh/256
  have h₃ : x-1 ≠ 0 := sub_ne_zero.mpr hx'
  have h₄ : 1-x-1 ≠ 0 := by simpa using hx
  simp only [mul_eq_zero,or_assoc] at ht
  rcases ht with h | h | h | h | h | h
  · exact .inl (sub_eq_zero.mp h)
  · exact .inr (.inl (sub_eq_zero.mp h))
  · right; right; left
    unfold T
    field_simp
    linear_combination -h
  · right; right; right; left
    unfold S T
    field_simp
    linear_combination -h
  · right; right; right; right; left
    unfold S T
    field_simp
    linear_combination -h
  right; right; right; right; right
  unfold S T
  field_simp
  linear_combination -h

theorem map_nhds_jInvariant {x : ℂ} (hx : x ≠ 0) (hx' : x ≠ 1) :
    map jInvariant (𝓝 x) = 𝓝 (jInvariant x) := by
  have h : AnalyticAt ℂ jInvariant x := by
    have ht : x^2*(1-x)^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ (sub_ne_zero.mpr hx'.symm))
    unfold jInvariant
    fun_prop
  refine le_antisymm h.continuousAt ?_
  apply h.eventually_constant_or_nhds_le_map_nhds.resolve_left
  intro he
  have ht : ∀ᶠ y in 𝓝 x, y ∈ ({x,S x,T x,S (T x),T (S x),S (T (S x))} : Set ℂ) := by
    filter_upwards [he,eventually_ne_nhds hx,eventually_ne_nhds hx'] with y he hy hy'
    exact jInvariant_fiber hx hx' hy hy' he
  exact (infinite_of_mem_nhds x ht) (show ({x,S x,T x,S (T x),T (S x),S (T (S x))} : Set ℂ).Finite by simp)

open Polynomial in
theorem exists_jInvariant (w : ℂ) : ∃ x : ℂ, x ≠ 0 ∧ x ≠ 1 ∧ jInvariant x = w := by
  let p : Polynomial ℂ := (1-X+X^2)^3 - C (w/256) * (X^2*(1-X)^2)
  have hd : p.natDegree = 6 := by unfold p; compute_degree!
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p (degree_ne_of_natDegree_ne (by rw [hd]; norm_num))
  have he : (1-x+x^2)^3 - w/256 * (x^2*(1-x)^2) = 0 := by
    simpa [IsRoot,p] using hx
  have h₀ : x ≠ 0 := by rintro rfl; norm_num at he
  have h₁ : x ≠ 1 := by rintro rfl; norm_num at he
  refine ⟨x,h₀,h₁,(div_eq_iff (mul_ne_zero (pow_ne_zero 2 h₀) (pow_ne_zero 2 (sub_ne_zero.mpr h₁.symm)))).mpr ?_⟩
  linear_combination 256 * he

end
end ZilberPink.Legendre
