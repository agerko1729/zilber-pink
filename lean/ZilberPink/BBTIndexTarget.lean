import ZilberPink.BBTSquareTarget
import ZilberPink.UFSubvarietyModel
import ZilberPink.GOCoordinates

/-!
# Arbitrary affine coordinate targets for period factors
-/

namespace ZilberPink.Coordinates.PeriodAffine
open Set Function MvPolynomial
noncomputable section

abbrev unit (d : ℕ) : MvPolynomial (Fin d) ℂ := 1
abbrev Space (d : ℕ) := AffinePrincipal.part (unit d)
abbrev model (d : ℕ) := AffinePrincipal.model (unit d)

variable {d : ℕ}

def into (w : Vec d) : AffinePrincipal.part (unit d) :=
  AffinePrincipal.into (unit d) ⟨w,by simp [AffinePrincipal.region]⟩

def coords : (model d).Points ≃ₜ Vec d where
  toFun := Subtype.val ∘ (AffinePrincipal.points (unit d)).symm
  invFun := (model d).point ∘ into
  left_inv y := (AffinePrincipal.points (unit d)).apply_symm_apply y
  right_inv w := congrArg Subtype.val ((AffinePrincipal.points (unit d)).symm_apply_apply ⟨w,by simp [AffinePrincipal.region]⟩)
  continuous_toFun := continuous_subtype_val.comp (AffinePrincipal.points (unit d)).symm.continuous
  continuous_invFun := (AffinePrincipal.points (unit d)).continuous.comp
    (continuous_id.subtype_mk (by simp [AffinePrincipal.region]))

theorem chart_into (w : Vec d) : (model d).chart 0 (into w) = Fin.cons 1 w := AffinePrincipal.chart_into _ _

theorem target_chart (y : (model d).Points) : (model d).chart 0 ((model d).value y) = Fin.cons 1 (coords y) := by
  obtain ⟨w,rfl⟩ := coords.symm.surjective y
  rw [coords.apply_symm_apply]
  exact chart_into _

@[simp] theorem coords_into (w : Vec d) : coords ((model d).point (into w)) = w :=
  coords.apply_symm_apply _

theorem isClosed_preimage {A : Set (Vec d)} {G : Set (PrimeChart.Pol d)}
    (he : ∀ y, y ∈ A ↔ ∀ p ∈ G, eval y p = 0) :
    IsClosed ((coords ∘ (model d).point) ⁻¹' A) := by
  let N := model d
  have hg : (coords ∘ N.point) ⁻¹' A =
      ⋂ p : G, {y | N.rep y 0 ≠ 0 → eval (N.chart 0 y) (rename Fin.succ p.val) = 0} := by
    ext y
    have hc : N.chart 0 y = Fin.cons 1 (coords (N.point y)) := target_chart (N.point y)
    have hd : N.rep y 0 ≠ 0 := AffinePrincipal.nonzero _ y
    simp only [mem_preimage,comp_apply,he,mem_iInter,mem_setOf_eq,eval_rename,hc]
    constructor
    · exact fun h p _ => h p.val p.property
    exact fun h p hp => h ⟨p,hp⟩ hd
  change IsClosed ((coords ∘ N.point) ⁻¹' A)
  rw [hg]
  exact isClosed_iInter fun p => N.isClosed_chart_equation _ _

end
end ZilberPink.Coordinates.PeriodAffine
