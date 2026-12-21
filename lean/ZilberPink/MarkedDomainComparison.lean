import ZilberPink.BKUFillingSources
import ZilberPink.ComparisonAdjointPointwise
import ZilberPink.GenericFiberComparison

/-!
# Comparing two marked domains
-/

/-!
## Comparison with full period models
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

open ComplexGerms
variable {A B : ModelObj} {r : ℕ} (V : Variation A.M r) (W : Variation B.M r)
    (hw : W.weight = V.weight) (hl : V.label = W.label)

include hl in
theorem orbitMatch_of_step_match {x u : A.X} {y v : B.X} (hu : u ∈ V.patch x) (hv : v ∈ W.patch y)
    (e : RationalChange r) (h : ∀ p, step V.label (e.l * V.H x u) p = step W.label (W.H y v) p) :
    WeightedVariation.OrbitMatch (A:=A) (B:=B) ⟨r,V,rfl⟩ ⟨r,W,hw⟩ u v := by
  have hV := V.polarized x u hu
  have hW := W.polarized y v hv
  rw [hw,←hl] at hW
  rw [←hl] at h
  have he := e.piece_image_of_step hV hW (fun p => (columnSpace_mul ..).symm.trans (h p))
  let i := W.transition hv (W.covers v)
  let j := V.transition (V.covers u) hu
  let φ := j.comp (e.reverse.comp i)
  let T : WeightedVariation A.M V.weight := ⟨r,V,rfl⟩
  let R : WeightedVariation B.M V.weight := ⟨r,W,hw⟩
  apply T.orbitMatch_of_representation (A:=A) (B:=B) R (φ.regularHom_act _)
  intro t ht
  have hi := (W.near_chartRepresentation_transition hv (W.covers v)).self.2.2.2 t ht
  have hj := (V.near_chartRepresentation_transition (V.covers u) hu).self.2.2.2 t ht
  change φ.act (torusOperator W.weight W.label (W.H v v) t) = torusOperator V.weight V.label (V.H u u) t
  change i.act _ = _ at hi
  change j.act _ = _ at hj
  dsimp only [φ]
  rw [RationalChange.comp_act,RationalChange.comp_act,hi,hw,←hl,
    e.reverse.act_torusOperator hW.basis hV.basis (fun p => e.reverse_image (he p)),hj]

include hl in
theorem plotMatch_of_domains (hW : W.data.a (whole B.X) ≤ W.data.p (whole B.X))
    (h : ∀ x : A.X, ∃ (y : B.X) (e : RationalChange r), A.M.Near x fun u =>
      e.l * V.H x u ∈ orbitFrames W.label (realIdentityGroup (W.genericGroup y)) (W.H y y)) :
    WeightedVariation.PlotMatch (A:=A) (B:=B) ⟨r,V,rfl⟩ ⟨r,W,hw⟩ := by
  intro _ d f hf _
  let x := f 0
  obtain ⟨y,e,hx⟩ := h x
  have hp := hf.eventually_of_near (V.openPatch x x (V.covers x))
  obtain ⟨F,hF⟩ := V.transversality x _ _ hf hp
  let D := fun t => e.l * F t
  have hD : ∀ᶠ t in 𝓝 0, D t ∈ orbitFrames W.label (realIdentityGroup (W.genericGroup y)) (W.H y y) := by
    filter_upwards [hF.flags,hf.eventually_of_near hx] with t ht hu
    apply mem_orbitFrames_of_step_eq _ _ hu
    · rw [show D t = e.l * F t from rfl,Matrix.det_mul]
      exact mul_ne_zero e.det_left_ne_zero ht.1
    · rw [←hl]
      exact fun p => step_mul_congr e.l (ht.2 p)
  obtain ⟨k,g,hg,hm⟩ := W.lift_flag_plot y
    (D:=D) (analytic_mul_frame (A:=fun _ => e.l) (fun _ _ => analyticAt_const) hF.analytic) hD hW
  refine ⟨g,hg,?_⟩
  filter_upwards [hp,hm,hF.flags] with t ht hu hv
  apply V.orbitMatch_of_step_match W hw hl ht hu.1 (k.comp e)
  intro p
  change step V.label (k.l * e.l * V.H x (f t)) p = _
  rw [mul_assoc]
  apply (step_mul_congr k.l (step_mul_congr e.l (hv.2 p).symm)).trans
  rw [hl]
  exact hu.2 p

include hl in
/-- It suffices to compare the domains at one pair of markings. -/
theorem plotMatch_of_domain (hW : W.data.a (whole B.X) ≤ W.data.p (whole B.X))
    (a : A.X) (b : B.X) (e : RationalChange r)
    (he : MapsTo (fun C => e.l * C) (orbitFrames V.label (realIdentityGroup (V.genericGroup a)) (V.H a a))
      (orbitFrames W.label (realIdentityGroup (W.genericGroup b)) (W.H b b))) :
    WeightedVariation.PlotMatch (A:=A) (B:=B) ⟨r,V,rfl⟩ ⟨r,W,hw⟩ := by
  apply V.plotMatch_of_domains W hw hl hW
  intro x
  letI := A.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (A.M.point x) (A.M.point a)
  let k := V.transportChange γ
  have hc := V.transportedFrame_mem_hodgeDomain A.smooth γ
  have hG := V.rational_genericGroup A.smooth x
  have hg := (V.exists_genericGroup_near A.smooth (V.openPatch x x (V.covers x))).1
  unfold GroupGerm at hg
  have hu := V.near_real_orbit_of_subset A.smooth (V.covers x) hG
    (pointGroup_le _ _ _ hG (V.torus_subset_genericGroup x))
  refine ⟨b,e.comp k,(hg.and hu).mono fun u ht => ?_⟩
  change e.l * k.l * V.H x u ∈ _
  rw [mul_assoc]
  apply he
  apply (V.rational_genericGroup A.smooth a).mem_real_orbit_trans _ hc
  exact k.mem_real_orbit_mul (V.transport_maps_genericGroup γ) (ht.2 (ht.1 (mem_univ u)).2)

end Variation

end
end ZilberPink.Coordinates
