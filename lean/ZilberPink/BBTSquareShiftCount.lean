import ZilberPink.BBTSquareShiftFibers
import ZilberPink.BBTSquareShifted

/-!
# Twelve parameters above the three singular period classes
-/

namespace ZilberPink.Legendre.ShiftPlane

open Coordinates AffineLine Set
noncomputable section

private def roots (a : ℂ) : Set ℂ := {x | x^2 = a}
private def lift (v : ℂ × ℂ) := 1 + (v.1 + v.2)/2

private theorem roots_ncard {a : ℂ} (ha : a ≠ 0) : (roots a).ncard = 2 := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  have hn : s ≠ -s := by
    intro h
    have ht : s = 0 := by linear_combination h/2
    exact ha (by rw [← hs,ht,zero_pow (by decide)])
  have h : roots a = {s,-s} := by
    ext x
    simp only [roots,mem_setOf_eq,← hs,mem_insert_iff,mem_singleton_iff,sq_eq_sq_iff_eq_or_eq_neg]
  rw [h,ncard_pair hn]

private theorem lift_data {a : ℂ} (ha : a ≠ 0) {z : ℂ × ℂ} (hz : z ∈ roots (a+4) ×ˢ roots a) :
    lift z ∉ triple ∧ parameter (lift z - 1) = z.1 := by
  have hu : z.1^2 = a+4 := hz.1
  have hv : z.2^2 = a := hz.2
  let y := lift z - 1
  have he : y^2 - z.1*y+1 = 0 := by unfold y lift; linear_combination (hv-hu)/4
  have hy : y ≠ 0 := by intro h; norm_num [h] at he
  constructor
  · simp only [triple,Finset.mem_insert,Finset.mem_singleton,not_or]
    refine ⟨fun h => ?_,fun h => hy (sub_eq_zero.mpr h),fun h => ?_⟩
    · rw [show y = -1 by simp [y,h]] at he
      exact ha (by linear_combination (z.1-2)*he - hu)
    rw [show y = 1 by norm_num [y,h]] at he
    exact ha (by linear_combination -(z.1+2)*he - hu)
  change parameter y = z.1
  unfold parameter
  field_simp
  linear_combination he

theorem ncard_fiber {a : ℂ} (ha : a ≠ 0) (h₄ : a+4 ≠ 0) : (fiber a).ncard = 4 := by
  let P := roots (a+4) ×ˢ roots a
  have hi : InjOn lift P := by
    intro z hz w hw he
    have h : z.1 = w.1 := by rw [← (lift_data ha hz).2,he,(lift_data ha hw).2]
    unfold lift at he
    exact Prod.ext h (by linear_combination 2*he - h)
  have he : coord '' fiber a = lift '' P := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      let y := coord x - 1
      let s := parameter y
      have h : s^2 = a+4 := by
        have hh : s^2 - 4 = a := (mem_fiber a x).mp hx
        linear_combination hh
      have hy : y ≠ 0 := second.nonzero x
      have hz : y^2 - s*y + 1 = 0 := by unfold s parameter; field_simp; ring
      refine ⟨(s,2*y-s),⟨h,?_⟩,?_⟩
      · change (2*y-s)^2 = a
        linear_combination h + 4*hz
      simp only [lift,y]
      ring
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨h₀,h⟩ := lift_data ha hz
    refine ⟨of _ h₀,(mem_fiber _ _).mpr ?_,rfl⟩
    rw [coord_of,h,t,show z.1^2 = a+4 from hz.1,add_sub_cancel_right]
  rw [← ncard_image_of_injective _ coord_injective,he,hi.ncard_image]
  change (roots (a+4) ×ˢ roots a).ncard = 4
  rw [ncard_prod,roots_ncard ha,roots_ncard h₄]

theorem singular_parameters (z : Space triple) :
    pair.chosenPeriodMap (product_monodromy z) ⁻¹' pair.hodgeSingular (product_monodromy z) =
      fiber 1 ∪ (fiber 4 ∪ fiber (1/2)) := by
  ext x
  exact (product_singular_iff z x).trans (values_node_iff x)

theorem ncard_singular_parameters (z : Space triple) :
    (pair.chosenPeriodMap (product_monodromy z) ⁻¹' pair.hodgeSingular (product_monodromy z)).ncard = 12 := by
  have hd {a b : ℂ} (h : a ≠ b) : Disjoint (fiber a) (fiber b) :=
    disjoint_left.mpr fun x hu hv => h (((mem_fiber _ _).mp hu).symm.trans ((mem_fiber _ _).mp hv))
  have h₁ := ncard_fiber (a := 1) (by norm_num) (by norm_num)
  have h₂ := ncard_fiber (a := 4) (by norm_num) (by norm_num)
  have h₃ := ncard_fiber (a := 1/2) (by norm_num) (by norm_num)
  have h₁' := finite_of_ncard_ne_zero (show (fiber 1).ncard ≠ 0 by omega)
  have h₂' := finite_of_ncard_ne_zero (show (fiber 4).ncard ≠ 0 by omega)
  have h₃' := finite_of_ncard_ne_zero (show (fiber (1/2)).ncard ≠ 0 by omega)
  have hh : Disjoint (fiber 1) (fiber 4 ∪ fiber (1/2)) :=
    (hd (by norm_num)).union_right (hd (by norm_num))
  rw [singular_parameters,ncard_union_eq hh h₁' (h₂'.union h₃'),
    ncard_union_eq (hd (by norm_num)) h₂' h₃',h₁,h₂,h₃]

end
end ZilberPink.Legendre.ShiftPlane
