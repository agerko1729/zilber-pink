import ZilberPink.BKUAnchorSimplePoint
import ZilberPink.MatchingLineRestrict

/-!
# Orbit rank under a pullback preserving monodromy Lie algebras

Equality in one marking implies equality in every marking. At a
point with maximal orbit rank upstairs the point Lie algebra
therefore contains the ambient monodromy Lie algebra.
-/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section

variable {A B : ModelObj} {r : ℕ} (V : Variation B.M r)
    {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)

theorem lie_monodromy_pullback_le (x : A.X) :
    lieSpace ((V.pullback hf).rational_algebraicMonodromy x) ≤ lieSpace (V.rational_algebraicMonodromy (f x)) :=
  lieSpace_mono _ _ (matrixClosure_le _ (V.rational_algebraicMonodromy (f x))
    fun _ he => mem_matrixClosure _ (V.pullback_monodromyGroup_le hf x he))

variable {x : A.X}
    (he : lieSpace ((V.pullback hf).rational_algebraicMonodromy x) =
      lieSpace (V.rational_algebraicMonodromy (f x)))

include he in
theorem lie_monodromy_pullback_eq_at (y : A.X) :
    lieSpace ((V.pullback hf).rational_algebraicMonodromy y) =
      lieSpace (V.rational_algebraicMonodromy (f y)) := by
  letI := A.M.pathConnected_points
  let W := V.pullback hf
  let γ := PathConnectedSpace.somePath (A.M.point x) (A.M.point y)
  let e := W.transportChange γ
  have h := V.transport_maps_algebraicMonodromy (hf.onPath γ).symm
  rw [V.transportChange_symm,← V.pullback_transportChange hf γ] at h
  refine le_antisymm (V.lie_monodromy_pullback_le hf y) fun T hT => ?_
  have hh : e.reverse.act T ∈ lieSpace (W.rational_algebraicMonodromy x) := he.ge (e.reverse.maps_lie h hT)
  rw [← e.act_reverse T]
  exact e.maps_lie (W.transport_maps_algebraicMonodromy γ) hh

include he in
theorem domain_pullback_eq_of_monodromy_lie :
    (V.pullback hf).data.a (whole A.X) = V.data.a (whole B.X) := by
  let W := V.pullback hf
  obtain ⟨y,_,hy⟩ := (W.domain_isGreatest (whole A.X)).1
  have hh := (W.pointOrbitRank_eq_iff_monodromy_le y).mp hy
  rw [V.lie_monodromy_pullback_eq_at hf he y] at hh
  exact hy.symm.trans ((V.pointOrbitRank_eq_iff_monodromy_le (f y)).mpr hh)

theorem lie_monodromy_pullback_lt_of_domain_lt (y : A.X)
    (h : (V.pullback hf).data.a (whole A.X) < V.data.a (whole B.X)) :
    lieSpace ((V.pullback hf).rational_algebraicMonodromy y) <
      lieSpace (V.rational_algebraicMonodromy (f y)) :=
  lt_of_le_of_ne (V.lie_monodromy_pullback_le hf y) fun he => h.ne (V.domain_pullback_eq_of_monodromy_lie hf he)

end
end ZilberPink.Coordinates.Variation
