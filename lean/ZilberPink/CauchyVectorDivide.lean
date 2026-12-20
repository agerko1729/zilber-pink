import ZilberPink.CauchyTestMap

/-!
# Dividing a tuple of tests away from its support
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

namespace CauchySystem

open Energy MeasureTheory
variable {Ω ι : Type} [Fintype ι] [TopologicalSpace Ω] {A : PlaneAtlas Ω}

def Clear (f : Test A ι) (x : ℂ) := ∀ i, Away A (f i).val x

def divided (f : Test A ι) (x : ℂ) : Test A ι := by
  classical
  exact if h : Clear f x then fun i => ⟨_,(h i).test (f i).property⟩ else 0

variable {f : Test A ι} {x y : ℂ}

theorem Clear.near (h : Clear f x) : ∀ᶠ t in 𝓝 x, Clear f t :=
  eventually_all.mpr fun i => (h i).near (f i).property.2

omit [Fintype ι] in
theorem Clear.div_apply (h : Clear f x) (i : ι) (z : Ω) :
    (divided f x i).val z = (f i).val z / (A.proj z - x) := by
  rw [divided,dif_pos h]
  rfl

omit [Fintype ι] in
theorem Clear.divided (h : Clear f x) (g : Clear f y) : Clear (divided f y) x := by
  unfold CauchySystem.divided
  rw [dif_pos g]
  exact fun i => (h i).mono (support_divide _ _ _)

theorem kernel_eq (C : Coeff A ι) (h : Clear (op C f) x) : divided (op C f) x = kernelTest C f x h := by
  unfold divided
  rw [dif_pos h]
  rfl

omit [Fintype ι] in
theorem sub_divided (hx : Clear f x) (hy : Clear f y) :
    divided f y - divided f x = (y-x) • divided (divided f x) y := by
  refine funext fun i => Subtype.ext (funext fun z => ?_)
  change (divided f y i).val z - (divided f x i).val z = (y-x) * (divided (divided f x) y i).val z
  rw [(hy.divided hx).div_apply,hy.div_apply,hx.div_apply]
  by_cases h : A.proj z = x
  · simp [(hx i).zero h]
  by_cases h' : A.proj z = y
  · simp [(hy i).zero h']
  field_simp [sub_ne_zero.mpr h,sub_ne_zero.mpr h']
  ring

end CauchySystem
end
end ZilberPink.RiemannCover
