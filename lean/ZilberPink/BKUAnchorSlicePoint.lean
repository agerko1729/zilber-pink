import ZilberPink.BKUAnchorRelative
import ZilberPink.MTDirectQuotient

/-!
# An optimal point stays optimal in a slice with another system present
-/

namespace ZilberPink.Coordinates.RelativeExcess

open Function Set Filter
open scoped Topology
noncomputable section

open ProjectiveModel OwnEnvelope

variable {A B : ModelObj} {r s m : ℕ} (ha : A.M.StableOverAlgebraics) (hb : B.M.StableOverAlgebraics)
    {U : Variation A.M r} {V : Variation B.M s} {W : Variation (A.product B).M m}
    (hu : W.LocalHodgeRepresentation (U.pullback (A.M.regular_fst B.M)))
    (hv : W.LocalHodgeRepresentation (V.pullback (A.M.regular_snd B.M)))
    (t : A.X) {x : B.X}

local instance : T1Space (A.M.Product B.M) := (A.M.segre B.M).t1

private theorem strict_in_slice {X D : ModelObj} {p q : ℕ}
    {K : Variation X.M p} {L : Variation D.M q} {f : X.X → D.X}
    (hg : X.M.RegularInCharts D.M f) (h : K.LocalHodgeRepresentation (L.pullback hg))
    {y : X.X} {z : D.X} {T : Subvariety X.X} (hlt : ZilberPink.point y < T)
    (he : hg.imageClosure (ZilberPink.point y) = ZilberPink.point z)
    (hm : sdim T ≤ sdim (hg.imageClosure T)) (hz : ZilberPink.point z ∈ optima L.data.e univ) :
    K.data.e (ZilberPink.point y) < K.data.e T := by
  have hd := sdim_strictMono X.smooth.1 hlt
  rw [X.point_dim] at hd
  have ht : ZilberPink.point z < hg.imageClosure T := by
    apply lt_of_le_of_ne
    · rw [←he]
      exact closure_mono (image_mono hlt.le)
    intro h'
    rw [←h',D.point_dim] at hm
    omega
  have h' := hz.2 _ (mem_univ _) ht
  have hi := h.increment X.smooth hlt.le
  rw [(L.pullback_ranks hg D.smooth _).2,(L.pullback_ranks hg D.smooth _).2,he] at hi
  simp only [Variation.source_defect_sdim,D.point_dim,X.point_dim] at h' ⊢
  omega

include hv in
theorem slice_optimum (hx : ZilberPink.point x ∈ optima V.data.e univ) :
    ZilberPink.point (⟨t,x⟩ : (A.product B).X) ∈ optima W.data.e (inside (univ ∩ (fun a : (A.product B).X => a.fst) ⁻¹' {t})) := by
  let y : (A.product B).X := ⟨t,x⟩
  let g := A.M.regular_snd B.M
  refine ⟨?_,fun Y hY hlt => ?_⟩
  · rintro _ rfl
    exact ⟨mem_univ _,rfl⟩
  have he : g.imageClosure (ZilberPink.point y) = ZilberPink.point x :=
    image_point (A:=A.product B) (B:=B) g (singleton_subset_iff.mpr rfl)
  have hs : Y ≤ A.M.productVariety B.M (ZilberPink.point t) (g.imageClosure Y) :=
    fun z hz => ⟨(hY hz).2,subset_closure ⟨z,hz,rfl⟩⟩
  have hm : sdim Y ≤ sdim (g.imageClosure Y) := by
    refine ((sdim_strictMono (A.product B).smooth.1).monotone hs).trans_eq ?_
    exact (A.M.sdim_productVariety B.M (ZilberPink.point t) (g.imageClosure Y)).trans (by rw [A.point_dim,zero_add])
  exact strict_in_slice (X:=A.product B) (D:=B) g hv hlt he hm hx

end
end ZilberPink.Coordinates.RelativeExcess
