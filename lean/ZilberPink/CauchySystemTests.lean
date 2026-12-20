import ZilberPink.RiemannCoverDistribution

/-!
# The test functions for a compactly supported matrix perturbation
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

namespace CauchySystem

open Energy MeasureTheory
variable {Ω ι : Type} [Fintype ι] [TopologicalSpace Ω] {A : PlaneAtlas Ω}

abbrev Test (A : PlaneAtlas Ω) (ι : Type) := ι → tests A
abbrev Coeff (A : PlaneAtlas Ω) (ι : Type) := ι → ι → tests A

variable (C : Coeff A ι)

def terms (f : Test A ι) (i : ι) : tests A := ∑ j, times (C i j).property.1 (f j)

def op : Test A ι →ₗ[ℂ] Test A ι where
  toFun f i := diff A plus (f i) - terms C f i
  map_add' f g := by
    funext i
    simp only [terms,Pi.add_apply,map_add,Finset.sum_add_distrib]
    abel
  map_smul' c f := by
    funext i
    simp only [terms,Pi.smul_apply,map_smul,smul_sub,Finset.smul_sum,RingHom.id_apply]

theorem op_apply (f : Test A ι) (i : ι) (x : Ω) :
    (op C f i).val x = W A plus (f i).val x - ∑ j, (C i j).val x * (f j).val x := by
  change _ - (terms C f i).val x = _
  unfold terms
  rw [Submodule.coe_sum,Finset.sum_apply]
  rfl

variable [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]

theorem lp_le {c : ℝ} {f g : tests A} (h : ∀ x, ‖f.val x‖ ≤ c * ‖g.val x‖) :
    ‖lp A f‖ ≤ c * ‖lp A g‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(lp_test f.property).coeFn_toLp,(lp_test g.property).coeFn_toLp] with x hf hg
  change ‖(lp_test f.property).toLp f.val x‖ ≤ c * ‖(lp_test g.property).toLp g.val x‖
  rw [hf,hg]
  exact h x

end CauchySystem
end
end ZilberPink.RiemannCover
