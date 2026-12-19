import ZilberPink.LegendreLine
import ZilberPink.LegendreModularFiber
import ZilberPink.DominatingModel

/-!
# The Legendre invariant as a surjective regular map to the whole affine line
-/

namespace ZilberPink.Legendre

open Function Set Coordinates AffineLine
noncomputable section

abbrev JTarget := model (∅ : Finset ℂ)

def jMap (x : Space twice) : Space ∅ := of (jInvariant (coord x)) (by simp)

theorem regular_jMap : (model twice).RegularInCharts JTarget jMap := by
  let t : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1
  let a := 256 * (1-t+t^2)^3
  let b := t^2*(1-t)^2
  intro x
  refine ⟨univ,0,0,![1,a],![1,b],isOpen_univ,mem_univ _,fun y _ => ?_⟩
  have hy : coord y ≠ 0 ∧ coord y ≠ 1 := by simpa [twice] using coord_notMem y
  refine ⟨one_ne_zero,one_ne_zero,fun j => ?_⟩
  fin_cases j
  · simp [JTarget]
  simp [JTarget,jMap,a,b,t,jInvariant,hy.1,sub_ne_zero.mpr hy.2.symm]

theorem surjective_jMap : Surjective jMap := by
  intro t
  obtain ⟨x,hx,hx',he⟩ := exists_jInvariant (coord t)
  exact ⟨of x (by simp [twice,hx,hx']),coord_injective he⟩

def jCoord : JTarget.Points ≃ₜ ℂ where
  toFun v := coord (JTarget.value v)
  invFun z := JTarget.point (of z (by simp))
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.comp (classicalLine ∅).symm.continuous
  continuous_invFun := (classicalLine ∅).continuous.comp (continuous_id.subtype_mk (by simp))

end
end ZilberPink.Legendre
