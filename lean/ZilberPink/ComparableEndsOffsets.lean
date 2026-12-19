import ZilberPink.ComparableEndsFlow
import ZilberPink.ComparableEndsKeep
import ZilberPink.ComparableEndsExtract

/-! # Convergent offsets for the divergent logarithmic parameters -/

namespace ZilberPink.Coordinates.JointCusp

open Filter Set WeightEstimate Matrix
open scoped Topology Matrix.Norms.Elementwise

variable {α : Type} {l : Filter α} {r k : ℕ} {D : Mat r} {N : Fin k → Mat r}

theorem exists_offset (A : Vec k →ₗ[ℂ] Vec r) {f : α → Vec k} {v : Vec r} (hv : Tendsto (A ∘ f) l (𝓝 v)) :
    ∃ (b : Vec k) (c : α → Vec k), Tendsto c l (𝓝 b) ∧ ∀ i, A (f i - c i) = 0 := by
  obtain ⟨B,hB⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨L,hL⟩ := B.exists_extend
  refine ⟨L v,L ∘ A ∘ f,(L.continuous_of_finiteDimensional.tendsto _).comp hv,fun i => ?_⟩
  have he : L (A (f i)) = B (A.rangeRestrict (f i)) := LinearMap.congr_fun hL (A.rangeRestrict (f i))
  have ha : A (B (A.rangeRestrict (f i))) = A (f i) := congrArg Subtype.val (LinearMap.congr_fun hB (A.rangeRestrict (f i)))
  simp only [Function.comp_apply,map_sub,he,ha,sub_self]

theorem Logs.direction_split (h : Logs N) (E : Chains D) (hr : D.map (starRingEnd ℂ) = D)
    {z : α → Vec k} {x : α → Vec r} {u : Vec r} {j : ℤ} {b : Vec r} {c : Vec k}
    (hu : star u = u) (hx : ∀ᶠ i in l, star (x i) = x i)
    (hz : Tendsto (fun i => z i + star (z i)) l (𝓝 c))
    (hh : Tendsto (fun i => E.keep j (x i + direction N u (z i))) l (𝓝 b)) :
    ∃ v w, Tendsto (fun i => E.keep j (x i)) l (𝓝 v) ∧
      Tendsto (fun i => E.keep j (direction N u (z i))) l (𝓝 w) := by
  have he := ((E.keep j).continuous.tendsto _).comp ((direction N u).continuous_of_finiteDimensional.tendsto _ |>.comp hz)
  have hv := ((hh.add hh.star).sub he).const_smul (1/2:ℂ)
  have hv' : Tendsto (fun i => E.keep j (x i)) l (𝓝 ((1/2:ℂ) • (b + star b - E.keep j (direction N u c)))) := by
    refine hv.congr' ?_
    filter_upwards [hx] with i hi
    simp only [Function.comp_apply,← E.keep_star hr,star_add,hi,← h.star_direction hu,map_add]
    module
  refine ⟨_,_,hv',(hh.sub hv').congr' (Eventually.of_forall fun i => ?_)⟩
  simp only [map_add,add_sub_cancel_left]

theorem Logs.continuous_action (h : Logs N) (v : Vec r) :
    Continuous (fun x => (action N x).mulVec v) :=
  (continuous_iff_continuousAt.mpr fun x => (analytic_action h.commute h.nilp x).continuousAt).matrix_mulVec continuous_const

end ZilberPink.Coordinates.JointCusp
