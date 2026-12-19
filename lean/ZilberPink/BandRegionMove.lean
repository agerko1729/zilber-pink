import ZilberPink.LevelReturnIdentity

/-!
# Moving a marked point within a relative open set on a curve
-/

namespace ZilberPink.RiemannCover.Model

open Set Function Filter Metric PathCover
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {n : ℕ} (M : Model P n) [ConnectedSpace M.Ω]

private theorem dense_transcendental : Dense {z : ℂ | ¬ IsAlgebraic ℚ z} := by
  have h : {z : ℂ | IsAlgebraic ℚ z}.Countable := by
    apply (countable_iUnion fun i => (HeightBox.scalars_finite i).countable).mono
    exact fun z hz => mem_iUnion.mpr ((HeightBox.exists_scalars_iff z).mpr hz)
  exact h.dense_compl ℂ

theorem joined_transcendental {U : Set (Coordinates.Vec (n+1))} (hu : IsOpen U)
    {z : Coordinates.Vec (n+1)} (hz : z ∈ M.F.affine ∩ U) :
    ∃ v, JoinedIn (M.F.affine ∩ U) z v ∧ ¬ IsAlgebraic ℚ (v 0) := by
  obtain ⟨w,hw⟩ := M.F.realized ⟨z,hz.1⟩
  change M.F.pos w = z at hw
  let f : M.Ω → ℂ := Subtype.val ∘ M.π
  have h : IsLocalHomeomorph f := (isOpen_punctured P).isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
    M.S.cover.isLocalHomeomorph
  obtain ⟨e,he,hf⟩ := h w
  let g := M.F.pos ∘ e.symm
  have h₀ : g (e w) = z := by simp only [g,comp_apply,e.left_inv he,hw]
  have hc : Continuous M.F.pos := continuous_subtype_val.comp M.F.affineEquiv.continuous
  have ht := e.map_source he
  have ho : e.target ∩ g ⁻¹' U ∈ 𝓝 (e w) := inter_mem (e.open_target.mem_nhds ht)
    ((hc.continuousAt.comp (e.symm.continuousAt ht)).preimage_mem_nhds (hu.mem_nhds (show g (e w) ∈ U from h₀.symm ▸ hz.2)))
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp ho
  have hv : ∃ v ∈ ball (e w) r, ¬ IsAlgebraic ℚ v :=
    (mem_closure_iff_nhds.mp (dense_transcendental (e w)) _ (ball_mem_nhds _ hr))
  obtain ⟨v,hv,hn⟩ := hv
  refine ⟨g v,?_,?_⟩
  · have hi := ((convex_ball _ _).isPathConnected ⟨_,mem_ball_self hr⟩).joinedIn _ (mem_ball_self hr) _ hv
    have hmap : MapsTo g (ball (e w) r) (M.F.affine ∩ U) := fun t h => ⟨M.F.pos_mem _,(hsub h).2⟩
    have hh := (hi.map_continuousOn (hc.comp_continuousOn (e.symm.continuousOn.mono (fun _ h => (hsub h).1)))).mono hmap.image_subset
    change JoinedIn _ (g (e w)) (g v) at hh
    rwa [h₀] at hh
  change ¬ IsAlgebraic ℚ (f (e.symm v))
  rwa [hf,e.right_inv (hsub hv).1]

end
end ZilberPink.RiemannCover.Model
