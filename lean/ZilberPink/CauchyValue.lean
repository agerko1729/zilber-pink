import ZilberPink.CauchyDistribution
import ZilberPink.CauchyVectorAnalytic
import ZilberPink.CauchyPlane

/-!
# Values of a bounded distribution on local solutions
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

namespace CauchySystem

open Energy MeasureTheory
open scoped ContDiff

variable {ι : Type} [Fintype ι] {C : Coeff plane ι} (T : Current C)
  {x : ℂ} {f g : Test plane ι}

def Current.read (f : Test plane ι) := transform T.val (op C f)

theorem Current.analytic (h : Clear (op C f) x) : AnalyticAt ℂ (T.read f) x := T.bound.analytic h

omit [Fintype ι] in
theorem injective_coordinate (x : ℂ) : Injective (coordinate (ι:=ι) plane x) := by
  intro f g he
  refine funext fun i => Subtype.ext (funext fun z => ?_)
  have h (w : ℂ) (hw : w ≠ x) : (f i).val w = (g i).val w :=
    mul_left_cancel₀ (sub_ne_zero.mpr hw) (congrArg (fun r : Test plane ι => (r i).val w) he)
  by_cases hz : z ≠ x
  · exact h z hz
  push Not at hz
  subst z
  have hh : (f i).val =ᶠ[𝓝[≠] x] (g i).val := eventually_mem_nhdsWithin.mono fun w hw => h w hw
  exact tendsto_nhds_unique (((f i).property.1.continuous.tendsto x).mono_left nhdsWithin_le_nhds |>.congr' hh)
    (((g i).property.1.continuous.tendsto x).mono_left nhdsWithin_le_nhds)

theorem Current.value_eq (h : Clear (op C f) x) {q : Test plane ι} (he : coordinate plane x q = op C f) :
    T.read f x = T.val q := by
  unfold Current.read transform
  rw [kernel_eq C h,injective_coordinate x ((coordinate_kernel C f x h).trans he.symm)]

/-- The local value depends only on the class modulo the
coordinate vanishing at the point. -/
theorem Current.linear_mod {κ : Type} [Fintype κ] (h : Clear (op C f) x) (g : κ → Test plane ι)
    (hg : ∀ i, Clear (op C (g i)) x) (c : κ → ℂ) (q : Test plane ι)
    (he : f = (∑ i, c i • g i) + coordinate plane x q) :
    T.read f x = ∑ i, c i * T.read (g i) x := by
  let k i := kernelTest C (g i) x (hg i)
  have hc (i) : coordinate plane x (k i) = op C (g i) := coordinate_kernel ..
  have hv (i) : T.val (k i) = T.read (g i) x := (T.value_eq (hg i) (hc i)).symm
  have hh : coordinate plane x ((∑ i, c i • k i) + op C q) = op C f := by
    rw [he,map_add,map_add,op_coordinate]
    simp only [map_sum,map_smul,hc]
  rw [T.value_eq h hh,map_add,T.zero,add_zero,map_sum]
  simp only [map_smul,smul_eq_mul,hv]

end CauchySystem
end
end ZilberPink.RiemannCover
