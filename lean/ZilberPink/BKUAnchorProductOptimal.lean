import ZilberPink.BKUAnchorRelative

/-!
# Optima in the fiber over an optimal singleton
-/

namespace ZilberPink.Coordinates.RelativeExcess

open Function Set Filter
open scoped Topology
noncomputable section

open ProjectiveModel OwnEnvelope

variable {A B : ModelObj} {r s : ℕ} (ha : A.M.StableOverAlgebraics) (hb : B.M.StableOverAlgebraics)
    {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) (he : ∀ σ t, f (ha.act σ t) = hb.act σ (f t))
    {W : Variation A.M r} {V : Variation B.M s} (h : W.LocalHodgeRepresentation (V.pullback hf))
    {C : Set A.X} {t : B.X} {Z : Subvariety A.X}

include h in
/-- Properness of the map and arithmeticity of the systems are unnecessary.
The first comparison uses the pulled-back system on the image closure.
The other comparison is internal to the fiber. -/
theorem fiber_optimum_of_optimum {P : Subvariety A.X} (ht : ZilberPink.point t ∈ optima V.data.e univ)
    (hx : P ∈ optima W.data.e (inside (univ ∩ f ⁻¹' {t}))) :
    P ∈ optima W.data.e univ := by
  letI := A.M.noetherian
  refine ⟨mem_univ _,fun Y _ hlt => ?_⟩
  obtain ⟨Z,hz,hle⟩ := exists_maximal_inside (hf.closed_fiberIn Y t)
    (show P ∈ inside (fiberIn f Y t) from fun _ hy => ⟨hlt.le hy,(hx.1 hy).2⟩)
  have hY : Z ≤ Y := fun _ hy => (hz.1 hy).1
  have hfz := image_point (A:=A) (B:=B) hf (Z:=Z) (t:=t) (fun _ hy => (hz.1 hy).2)
  have hp : ZilberPink.point t ≤ hf.imageClosure Y := by
    rw [←hfz]
    exact closure_mono (image_mono hY)
  rcases hp.eq_or_lt with eq | lt
  · refine hx.2 Y ?_ hlt
    intro z hz'
    have hy : f z ∈ (hf.imageClosure Y : Set B.X) := subset_closure ⟨z,hz',rfl⟩
    rw [←eq] at hy
    exact ⟨mem_univ _,hy⟩
  have hd := hf.fiber_dim hz
  have hpr := ht.2 _ (mem_univ _) lt
  have hs : W.data.e P ≤ W.data.e Z := by
    rcases hle.eq_or_lt with eq | lt'
    · rw [eq]
    exact (hx.2 _ (fun _ hy => ⟨mem_univ _,(hz.1 hy).2⟩) lt').le
  have hi := h.increment A.smooth hY
  rw [(V.pullback_ranks hf B.smooth _).2,(V.pullback_ranks hf B.smooth _).2,hfz] at hi
  simp only [Variation.source_defect_sdim,B.point_dim] at hpr hs ⊢
  omega

end
end ZilberPink.Coordinates.RelativeExcess
