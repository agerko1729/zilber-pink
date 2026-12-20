import ZilberPink.CauchyPlane
import ZilberPink.CauchyTestMap

/-!
# Representing a local smooth germ by compactly supported tests
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

namespace CauchySystem

open Energy MeasureTheory
open scoped ContDiff

variable {ι : Type} {x : ℂ}

def smooth (f : ℂ → ℂ) (x : ℂ) := ContDiffAt ℝ ∞ f x

theorem smooth_analytic {f : ℂ → ℂ} (hf : AnalyticAt ℂ f x) : smooth f x :=
  (show AnalyticAt ℝ f x from hf.restrictScalars).contDiffAt

theorem cut_germ (f : ℂ → ℂ) (b : Scalar) (h : ∀ z ∈ tsupport b.val, smooth f z) :
    b.val * f ∈ tests plane := by
  refine ⟨smooth_iff.mpr fun z => ?_,b.property.2.mul_right⟩
  by_cases hz : z ∈ tsupport b.val
  · exact (b.property.1 z).mul (h z hz)
  apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with t ht
  exact mul_eq_zero_of_left ht _

theorem represent {f : ℂ → ℂ} (h : ∀ᶠ z in 𝓝 x, smooth f z) :
    ∃ g : Scalar, g.val =ᶠ[𝓝 x] f := by
  obtain ⟨B,hB⟩ := Spot.exists_small (A := plane) h
  have hs := cut_germ f ⟨B.bump,B.selector.test⟩ (fun _ ht => hB (B.supported ht))
  refine ⟨⟨_,hs⟩,?_⟩
  filter_upwards [B.selector.one] with z hz
  exact (congrArg (· * f z) hz).trans (one_mul _)

theorem divisible {f : Scalar} {q : ℂ → ℂ} (hq : ∀ᶠ z in 𝓝 x, smooth q z)
    (he : ∀ᶠ z in 𝓝 x, f.val z = (z-x) * q z) : ∃ g : Scalar, times (coord_field plane x) g = f := by
  let Z := times (coord_field plane x)
  obtain ⟨k,hk⟩ := represent hq
  let b := f - Z k
  have hb : Away plane b.val x := by
    apply away
    filter_upwards [he,hk] with t ht ht'
    exact sub_eq_zero.mpr (ht.trans (congrArg ((t-x)*·) ht'.symm))
  let u : Scalar := ⟨_,hb.test b.property⟩
  have hu : Z u = b := Subtype.ext hb.cancel
  refine ⟨u+k,?_⟩
  change Z (u+k) = f
  rw [map_add,hu]
  exact sub_add_cancel _ _

end CauchySystem
end
end ZilberPink.RiemannCover
