import ZilberPink.BKUVectorEquivalent
import ZilberPink.PointMotionEscape
import ZilberPink.CurveOptima

/-!
# Short tensors and escaping sequences on a curve with finite arithmetic optima
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

open Precision

theorem motionEscapeTest_of_finite {A : Set B.X}
    (hf : (optima V.data.e (B.M.arithmeticInside A)).Finite) : B.MotionEscapeTest V A := by
  obtain ⟨N,hN⟩ := (hf.image B.M.chartCost).bddAbove
  intro Z hz hc
  have ha := hN (mem_image_of_mem _ (hz N))
  have ht := hc N
  omega

/-- In dimension one every proper subvariety is a point. If the
whole base is an eligible competitor, restricting to arithmetic
competitors cannot create an additional optimum. -/
theorem arithmetic_optima_subset_on_curve (hd : sdim (whole B.X) ≤ 1) :
    optima V.data.e (B.M.arithmeticInside univ) ⊆ optima V.data.e univ := by
  letI := B.M.t1
  intro Y hY
  refine ⟨mem_univ _,fun Z _ hlt => hY.2 Z ?_ hlt⟩
  have he : Z = whole B.X := by
    by_contra hn
    obtain ⟨v,rfl⟩ := eq_point_of_lt_curve B.smooth.1 hd hn
    obtain ⟨y,hy⟩ := Y.isIrreducible.1
    have hy' : y = v := hlt.le hy
    exact hlt.not_ge (singleton_subset_iff.mpr (hy' ▸ hy))
  rw [he]
  exact ⟨subset_univ _,B.M.definedOverAlgebraics_univ⟩

/-- The marks are needed only at arithmetic points. A rank loss of
at least two makes each such point optimal among arithmetic competitors. -/
theorem shortPointBits_on_curve (hb : B.M.StableOverAlgebraics) (hd : sdim (whole B.X) ≤ 1)
    (A : Set B.X) (hf : (optima V.data.e (B.M.arithmeticInside A)).Finite) :
    V.ShortPointBits (A ∩ {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole B.X)}) := by
  letI := B.M.t1
  let z := Classical.arbitrary B.X
  obtain ⟨d,ht⟩ := V.exists_mark_of_intrinsic_height B.smooth hb z
  obtain ⟨N,hN⟩ := (hf.image (fun Y => (2+B.M.chartCost Y)^d * V.intrinsicHeight Y)).bddAbove
  apply VisiblePointBits.short
  apply LocalVectorBits.visible
  apply MarkedPointBits.localVectors
  refine ⟨z,fun _ => N,subpower_const tendsto_id N,.of_forall fun b x hx => ?_⟩
  intro Z hZ
  have ha := hb.defined_of_chartBounded hZ
  have hp : Z = point x := rfl
  have ho : Z ∈ optima V.data.e (B.M.arithmeticInside A) := by
    refine ⟨⟨singleton_subset_iff.mpr hx.1,ha⟩,fun Y _ hy => ?_⟩
    have he : Y = whole B.X := by
      by_contra hn
      obtain ⟨v,rfl⟩ := eq_point_of_lt_curve B.smooth.1 hd hn
      have he' : x = v := hy.le (mem_singleton x)
      exact hy.ne (hp.trans (congrArg point he'))
    rw [he,hp]
    change V.data.a (point x) - sdim (point x) < V.data.a (whole B.X) - sdim (whole B.X)
    rw [V.domain_point,B.point_dim]
    have hh : V.pointOrbitRank x + 2 ≤ V.data.a (whole B.X) := hx.2
    omega
  obtain ⟨t,hh⟩ := ht Z ha
  exact ⟨t,hh.trans ((hN (mem_image_of_mem _ ho)).trans Nat.lt_two_pow_self.le)⟩

end Variation

end
end ZilberPink.Coordinates
