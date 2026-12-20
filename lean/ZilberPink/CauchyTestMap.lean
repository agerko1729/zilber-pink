import ZilberPink.CauchySystemTests
import ZilberPink.CauchyAbsorb

/-!
# Commuting the test operator with holomorphic coordinate multiplication
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

namespace CauchySystem

open Energy MeasureTheory
variable {Ω ι : Type} [Fintype ι] [TopologicalSpace Ω] {A : PlaneAtlas Ω}

variable (C : Coeff A ι)

def coordinate (A : PlaneAtlas Ω) (x : ℂ) : Test A ι →ₗ[ℂ] Test A ι where
  toFun f i := times (coord_field A x) (f i)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' a f := funext fun i => (times (coord_field A x)).map_smul a (f i)

theorem op_coordinate (x : ℂ) (f : Test A ι) :
    op C (coordinate A x f) = coordinate A x (op C f) := by
  refine funext fun i => Subtype.ext (funext fun z => ?_)
  rw [op_apply]
  change W A plus (coord A x * (f i).val) z - (∑ j, (C i j).val z * (coord A x z * (f j).val z)) =
    coord A x z * (op C f i).val z
  rw [op_apply,W_mul _ (coord_field A x) (f i).property.1,W_coord,zero_mul,zero_add,mul_sub,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

def kernelTest (f : Test A ι) (x : ℂ) (hx : ∀ i, Away A (op C f i).val x) : Test A ι :=
  fun i => ⟨_,(hx i).test (op C f i).property⟩

theorem coordinate_kernel (f : Test A ι) (x : ℂ) (hx : ∀ i, Away A (op C f i).val x) :
    coordinate A x (kernelTest C f x hx) = op C f :=
  funext fun i => Subtype.ext (hx i).cancel

end CauchySystem
end
end ZilberPink.RiemannCover
