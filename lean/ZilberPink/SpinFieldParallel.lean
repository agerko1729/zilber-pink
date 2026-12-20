import ZilberPink.SpinFieldTransport
import ZilberPink.SpinFieldParam

/-!
# Algebraic parameters correspond under a rational Hodge similitude near regular points
-/

namespace ZilberPink.Fuchsian.SpinSquare.PointField

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PlaneVariation
variable {P Q : Finset ℂ} {V : Variation (model P) 3} {W : Variation (model Q) 3}
    {i : Space P} {k : Space Q} {A A' : ℂ → Mat 3} {C : Realization V A} {C' : Realization W A'}
    {j l : Fin 3} {s t x y : ℂ} {R : RationalChange 3}

open Infinitesimal
variable {δ : ArithmeticDerivation} {B B' : ℂ → Mat 3}

variable (h : Good C j) (h' : Good C' l)
    (hx : ∀ᶠ t in 𝓝 x, Active C i j t) (hy : ∀ᶠ t in 𝓝 y, Active C' k l t)
    (hR : Cross.Similarity (V.Q i) (W.Q k) R) (he : Cross.Match (ray C j i) (ray C' l k) R.l x y)

include h h' hx hy hR he

theorem tangent_match (δ : ArithmeticDerivation) :
    ∃ c : ℂ, c ≠ 0 ∧ R.l.mulVec (ray C j i x) = c • ray C' l k y ∧ ∃ a : ℂ,
      (c * δ y) • deriv (ray C' l k) y = δ x • R.l.mulVec (deriv (ray C j i) x) + a • ray C' l k y := by
  obtain ⟨G,hG,hg⟩ := exists_canonical h.weight h.moving h.regular hx δ
  obtain ⟨G',hG',hg'⟩ := exists_canonical h'.weight h'.moving h'.regular hy δ
  obtain ⟨a,ha⟩ := Cross.discrepancy_scalar h.weight h'.weight h.regular h'.regular hx hy hG hG' hg hg' hR he
  obtain ⟨b,hb⟩ := h.tangent_at hx.self_of_nhds hG hg
  obtain ⟨e,he'⟩ := h'.tangent_at hy.self_of_nhds hG' hg'
  obtain ⟨c,hc⟩ := he
  have hn : c ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at hc
    exact hx.self_of_nhds.ray.nonzero (R.flatEquiv.injective (hc.trans (mulVec_zero R.l).symm))
  exact ⟨c,hn,hc,_,parallel hc ha hb he'⟩

theorem parameter_algebraic (ha : IsAlgebraic ℚ x) : IsAlgebraic ℚ y := by
  apply ArithmeticDerivation.detects
  intro δ
  obtain ⟨c,hc,_,b,hb⟩ := tangent_match h h' hx hy hR he δ
  rw [δ.kills ha,zero_smul,zero_add] at hb
  by_contra hn
  have hk : deriv (ray C' l k) y = ((c * δ y)⁻¹ * b) • ray C' l k y := by
    rw [←smul_smul,←hb,inv_smul_smul₀ (mul_ne_zero hc hn)]
  exact hy.self_of_nhds.ray.moving _ hk

end
end ZilberPink.Fuchsian.SpinSquare.PointField
