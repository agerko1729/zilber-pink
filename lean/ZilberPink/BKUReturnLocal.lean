import ZilberPink.BKUReturnOrbit
import ZilberPink.BKUAnchorMonodromyRank
import ZilberPink.RealOrbitRegular
import ZilberPink.AARReference

/-!
# Local Hodge correspondences from a rational return

Every sufficiently close flag has a translated flag represented
within any prescribed neighborhood of the central point.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter ComplexGerms
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    (ha : V.data.a (whole X) = 1) (x : X) (e : RationalChange r)
    (he : e.l ∈ V.genericGroup x)
    (hfix : ∀ p, step V.label (e.l * V.H x x) p = step V.label (V.H x x) p)
    (hm : ¬ M.Near x (fun y => ∀ p, step V.label (e.l * V.H x y) p = step V.label (V.H x y) p))

include hs ha he hfix hm in
theorem near_matching_of_return {J : X → Prop} (hJ : M.Near x J) :
    M.Near x (fun y => ∃ z, J z ∧ ∀ p, step V.label (e.l * V.H x y) p = step V.label (V.H x z) p) := by
  let G := V.genericGroup x
  let O := orbitFrames V.label (realIdentityGroup G) (V.H x x)
  have hG := V.rational_genericGroup hs x
  have hT := V.torus_subset_genericGroup x
  have hB := V.polarized x x (V.covers x)
  have hM : MapsTo e.act G G := by
    intro A hA
    have ht := hG.inv_mem he
    rw [Matrix.inv_eq_right_inv e.lv] at ht
    exact hG.mul_mem _ (hG.mul_mem _ he _ hA) _ ht
  obtain ⟨P⟩ := hs.2.exists_local_plot x
  have hx : P.g 0 ∈ V.patch x := P.center.symm ▸ V.covers x
  obtain ⟨F,hF⟩ := V.transversality x _ _ P.plot (P.plot.eventually_of_near (V.openPatch _ _ hx))
  have hf : AnalyticAt ℂ F 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (hF.analytic i)
  have hh := (V.exists_genericGroup_near hs (V.openPatch x x (V.covers x))).1
  unfold GroupGerm at hh
  have hO : M.Near x fun y => V.H x y ∈ O :=
    (hh.and (V.near_real_orbit_of_subset hs (V.covers x) hG (pointGroup_le _ _ _ hG hT))).mono
      fun y h => h.2 (h.1 (mem_univ y)).2
  have h₁ : ∀ᶠ t in 𝓝 0, F t ∈ O := by
    filter_upwards [hF.flags,P.plot.eventually_of_near (P.center.symm ▸ hO)] with t h k
    rw [P.center] at k
    exact mem_orbitFrames_of_step_eq h.1 h.2 k
  have hr : RegularAt (flagSlice V.label O (F 0)) 1 1 := by
    have hd := hG.regularAt_realOrbit_of_mem hB hT h₁.self_of_nhds
    have hR := domain_eq_generic_rank (B:=⟨X,n,M,hs⟩) V x
    rw [←hR,ha] at hd
    exact hd
  have he₀ : ∀ p, step V.label (e.l * F 0) p = step V.label (F 0) p := by
    have h : ∀ p, step V.label (F 0) p = step V.label (V.H x x) p := by
      simpa only [Function.comp_apply,P.center] using hF.flags.self_of_nhds.2
    exact fun p => (step_mul_congr e.l (h p)).trans ((hfix p).trans (h p).symm)
  have hn : ∃ᶠ t in 𝓝 0, ¬ ∀ p, step V.label (e.l * F t) p = step V.label (F t) p := by
    intro h
    apply hm
    apply P.near_of_eventually
    filter_upwards [hF.flags,h] with t ht he' p
    exact (step_mul_congr e.l (ht.2 p).symm).trans (((not_not.mp he') p).trans (ht.2 p))
  have hU := (P.plot.eventually_of_near (P.center.symm ▸ hJ)).and hF.flags
  have hh' := e.orbitFlags_matching hG hM hB.basis hr hf h₁ he₀ hn hU
  apply P.near_of_eventually
  filter_upwards [hF.flags,hh'] with t ht hz
  obtain ⟨s,⟨hJs,hs'⟩,hsteps⟩ := hz
  exact ⟨P.g s,hJs,fun p => (step_mul_congr e.l (ht.2 p).symm).trans ((hsteps p).trans (hs'.2 p))⟩

end
end ZilberPink.Coordinates.Variation
