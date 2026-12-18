import ZilberPink.ConeHypersurface
import ZilberPink.WeierstrassCoordinates

/-!
# Separating points by projecting a cone

If one affine line with exterior direction misses the cone, no
homogeneous hypersurface lies in it. Assuming full projections
produce hypersurfaces, each exterior direction then has a parallel
line missing the cone. Interchanging the direction and the base
point gives a projection separating any specified exterior point.
-/

namespace ZilberPink.Coordinates

open Set MvPolynomial

namespace Cone

variable {d : ℕ} {S : Set (Vec (d + 1))} (e : (Vec d × ℂ) ≃L[ℂ] Vec (d + 1))

theorem mem_projection_iff (w : Vec (d + 1)) :
    (e.symm w).1 ∈ projection e S ↔ ∃ z : ℂ, w + z • e (0, 1) ∈ S := by
  have he (z : ℂ) : w + z • e (0, 1) = e ((e.symm w).1, (e.symm w).2 + z) := by
    calc
      _ = e (e.symm w + z • (0, 1)) := by rw [map_add, map_smul, e.apply_symm_apply]
      _ = _ := congrArg e (Prod.ext (by simp) (by simp))
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z - (e.symm w).2, ?_⟩
    simpa only [he, add_sub_cancel] using hz
  · rintro ⟨z, hz⟩
    exact ⟨(e.symm w).2 + z, (he z) ▸ hz⟩

theorem ContainsHypersurface.projection_eq_univ (h : ContainsHypersurface S)
    (he : e (0, 1) ∉ S) : projection e S = univ := by
  refine eq_univ_of_forall fun x => ?_
  have hp := (mem_projection_iff e (e (x, 0))).mpr (h.meets_line he _)
  simpa only [e.symm_apply_apply] using hp

private theorem separates_of_projection (h : AlgebraicCone (projection e S))
    {w : Vec (d + 1)} (hw : ∀ z : ℂ, w + z • e (0, 1) ∉ S) :
    ∃ p : MvPolynomial (Fin (d + 1)) ℂ, (∀ x ∈ S, eval x p = 0) ∧ eval w p ≠ 0 := by
  let L := (LinearMap.fst ℂ (Vec d) ℂ).comp e.symm.toLinearEquiv.toLinearMap
  have hn : L w ∉ projection e S := by
    intro h
    obtain ⟨z, hz⟩ := (mem_projection_iff e w).mp h
    exact hw z hz
  obtain ⟨P, he⟩ := h.1
  rw [he, mem_setOf_eq] at hn
  push Not at hn
  obtain ⟨p, hp, h₀⟩ := hn
  obtain ⟨q, hq⟩ := linear_pullback L p
  refine ⟨q, fun x hx => ?_, by rwa [hq]⟩
  have hx' : L x ∈ projection e S := (mem_projection_iff e x).mpr ⟨0, by simpa using hx⟩
  rw [he] at hx'
  rw [hq]
  exact hx' p hp

end Cone

namespace AnalyticCone

variable {d : ℕ} {T : Set (Vec (d + 1))} (h : AnalyticCone T)

include h

/-- If all projections along exterior directions are algebraic
and proper, the cone is algebraic. -/
theorem algebraic_of_proper_projections
    (hp : ∀ e : (Vec d × ℂ) ≃L[ℂ] Vec (d + 1), e (0, 1) ∉ T →
      AlgebraicCone (Cone.projection e T) ∧ Cone.projection e T ≠ univ) :
    AlgebraicCone T := by
  have hsep (w : Vec (d + 1)) (hw : w ∉ T) :
      ∃ p : MvPolynomial (Fin (d + 1)) ℂ, (∀ x ∈ T, eval x p = 0) ∧ eval w p ≠ 0 := by
    obtain ⟨e, he⟩ := Weierstrass.coordinates_of_direction
      (show w ≠ 0 from fun hz => hw (hz.symm ▸ h.zero_mem))
    have he₁ : e (0, 1) = w := by simpa using he 1
    have hne := (hp e (he₁.symm ▸ hw)).2
    obtain ⟨a, ha⟩ : ∃ a, a ∉ Cone.projection e T := by
      by_contra! hk
      exact hne (eq_univ_of_forall hk)
    let y := e (a, 0)
    have hm (z : ℂ) : y + z • w ∉ T := by
      intro hz
      have hv := (Cone.mem_projection_iff e y).mpr ⟨z, by rwa [he₁]⟩
      exact ha (by simpa [y] using hv)
    have hy : y ∉ T := by simpa using hm 0
    obtain ⟨k, hk⟩ := Weierstrass.coordinates_of_direction
      (show y ≠ 0 from fun hz => hy (hz.symm ▸ h.zero_mem))
    have hk₁ : k (0, 1) = y := by simpa using hk 1
    apply Cone.separates_of_projection k (hp k (hk₁.symm ▸ hy)).1
    intro z hz
    rw [hk₁] at hz
    by_cases h₀ : z = 0
    · exact hw (by simpa [h₀] using hz)
    have hv := h.smul_mem _ hz z⁻¹
    rw [smul_add, smul_smul, inv_mul_cancel₀ h₀, one_smul, add_comm _ y] at hv
    exact hm z⁻¹ hv
  refine ⟨⟨{p | ∀ x ∈ T, eval x p = 0}, ?_⟩, fun v hv a _ => h.smul_mem v hv a⟩
  ext w
  constructor
  · exact fun hw _ hp => hp w hw
  · intro hw
    by_contra hn
    obtain ⟨p, hp, hn⟩ := hsep w hn
    exact hn (hw p hp)

/-- One missing line suffices if any full projection would
force containment of a homogeneous hypersurface. -/
theorem algebraic_of_projections
    (hp : ∀ e : (Vec d × ℂ) ≃L[ℂ] Vec (d + 1), e (0, 1) ∉ T →
      AlgebraicCone (Cone.projection e T))
    (hf : ∀ e : (Vec d × ℂ) ≃L[ℂ] Vec (d + 1), e (0, 1) ∉ T →
      Cone.projection e T = univ → Cone.ContainsHypersurface T)
    {v y : Vec (d + 1)} (hv : v ∉ T) (hy : ∀ z : ℂ, y + z • v ∉ T) :
    AlgebraicCone T := by
  refine h.algebraic_of_proper_projections fun e he => ⟨hp e he, fun heq => ?_⟩
  obtain ⟨z, hz⟩ := (hf e he heq).meets_line hv y
  exact hy z hz

end AnalyticCone
end ZilberPink.Coordinates
